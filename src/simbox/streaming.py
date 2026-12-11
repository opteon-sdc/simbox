"""Run a subprocess while streaming its output, record by record, to a progress parser.

``run_streaming`` is a drop-in for ``subprocess.run(..., capture_output=True, text=True)``
for long-running tools whose progress we want to surface live (ninja/cargo builds, curl
download meters). Output is split into records on both ``\\n`` and ``\\r`` so in-place
progress meters (curl, cargo's progress bar) produce one record per redraw.

Guarantees (see COMMON_ISSUES.md §8):

* pipes are drained on reader threads with non-blocking ``selectors`` reads bounded by the
  wall-clock deadline and a stop event; each reader closes its own selector and pipe, so a
  grandchild that keeps the pipe open never leaks a thread or an FD;
* every ``poll``/``terminate``/``kill`` is serialized under one lock, and termination
  escalates ``SIGTERM`` -> ``SIGKILL`` after a short grace window;
* captured output is bounded (only the last ``max_capture_bytes`` of each stream are kept);
* a misbehaving ``on_record`` callback never breaks the command it is observing.
"""

from __future__ import annotations

import contextlib
import logging
import os
import selectors
import subprocess
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from typing import IO, Any

__all__ = ["DEFAULT_MAX_CAPTURE_BYTES", "StreamingResult", "run_streaming", "tidy_output"]

logger = logging.getLogger(__name__)

DEFAULT_MAX_CAPTURE_BYTES = 4 * 1024 * 1024
_MAX_RECORD_BYTES = 16 * 1024
_READ_CHUNK = 65536
_POST_EXIT_DRAIN_SECONDS = 2.0
_TERM_GRACE_SECONDS = 0.5
_KILL_WAIT_SECONDS = 2.0


DEFAULT_TIDY_MAX_LINES = 200


def tidy_output(text: str, *, max_lines: int = DEFAULT_TIDY_MAX_LINES) -> str:
    """Make captured output readable in an error message.

    Progress meters redraw a line with ``\\r`` many times (curl, cargo's bar, git); keep
    only each line's final state, drop blank lines, and keep the last ``max_lines`` lines,
    which is where a failure's cause is.
    """
    lines: list[str] = []
    for raw in text.split("\n"):
        segments = [seg for seg in raw.split("\r") if seg.strip()]
        if segments:
            lines.append(segments[-1].rstrip())
    if len(lines) > max_lines:
        omitted = len(lines) - max_lines
        lines = [f"[... {omitted} earlier lines omitted ...]", *lines[-max_lines:]]
    return "\n".join(lines)


class StreamingResult(subprocess.CompletedProcess[str]):
    """``CompletedProcess`` plus flags telling whether captured output was cut to its tail."""

    def __init__(
        self,
        args: Sequence[str],
        returncode: int,
        stdout: str,
        stderr: str,
        *,
        stdout_truncated: bool = False,
        stderr_truncated: bool = False,
    ) -> None:
        super().__init__(list(args), returncode, stdout, stderr)
        self.stdout_truncated = stdout_truncated
        self.stderr_truncated = stderr_truncated


class _TailBuffer:
    def __init__(self, max_bytes: int) -> None:
        self._max = max_bytes
        self._buf = bytearray()
        self.truncated = False

    def extend(self, data: bytes) -> None:
        self._buf.extend(data)
        overflow = len(self._buf) - self._max
        if overflow > 0:
            del self._buf[:overflow]
            self.truncated = True

    def text(self) -> str:
        return self._buf.decode("utf-8", errors="replace")


class _RecordSplitter:
    """Split a byte stream into records on ``\\r`` / ``\\n`` and hand each to ``emit``."""

    def __init__(self, emit: Callable[[str], None]) -> None:
        self._emit = emit
        self._pending = bytearray()
        self._overlong = False

    def feed(self, data: bytes) -> None:
        start = 0
        for idx, byte in enumerate(data):
            if byte in (0x0A, 0x0D):
                self._push(data[start:idx])
                self._finish()
                start = idx + 1
        if start < len(data):
            self._push(data[start:])

    def flush(self) -> None:
        self._finish()

    def _push(self, part: bytes) -> None:
        if self._overlong:
            return
        if len(self._pending) + len(part) > _MAX_RECORD_BYTES:
            # A record this long is not a progress line; drop it rather than buffer it.
            self._pending.clear()
            self._overlong = True
            return
        self._pending.extend(part)

    def _finish(self) -> None:
        if self._pending and not self._overlong:
            self._emit(self._pending.decode("utf-8", errors="replace"))
        self._pending.clear()
        self._overlong = False


def _drain(
    stream: IO[bytes] | None,
    capture: _TailBuffer,
    splitter: _RecordSplitter,
    *,
    deadline: float,
    stop_event: threading.Event,
) -> None:
    """Read ``stream`` until EOF, the deadline, or ``stop_event``; always closes the pipe."""
    if stream is None:
        return
    selector: selectors.DefaultSelector | None = None
    registered = False
    fd = -1
    try:
        fd = stream.fileno()
        with contextlib.suppress(OSError):
            os.set_blocking(fd, False)
        selector = selectors.DefaultSelector()
        selector.register(fd, selectors.EVENT_READ)
        registered = True
        while not stop_event.is_set():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return
            if not selector.select(timeout=min(0.05, remaining)):
                continue
            while not stop_event.is_set():
                try:
                    chunk = os.read(fd, _READ_CHUNK)
                except BlockingIOError:
                    break
                if not chunk:
                    return
                capture.extend(chunk)
                splitter.feed(chunk)
    except (OSError, ValueError):
        return
    finally:
        splitter.flush()
        if selector is not None:
            if registered:
                with contextlib.suppress(Exception):
                    selector.unregister(fd)
            with contextlib.suppress(Exception):
                selector.close()
        with contextlib.suppress(OSError, ValueError):
            stream.close()


def _wait_locked(proc: subprocess.Popen[bytes], lock: threading.Lock, timeout: float) -> int | None:
    end = time.monotonic() + max(0.0, timeout)
    delay = 0.005
    while True:
        with lock:
            rc = proc.poll()
        if rc is not None:
            return rc
        remaining = end - time.monotonic()
        if remaining <= 0:
            return None
        time.sleep(min(delay, remaining))
        delay = min(delay * 2, 0.1)


def _terminate(proc: subprocess.Popen[bytes], lock: threading.Lock) -> None:
    with lock:
        if proc.poll() is not None:
            return
        with contextlib.suppress(OSError):
            proc.terminate()
    if _wait_locked(proc, lock, _TERM_GRACE_SECONDS) is None:
        with lock:
            if proc.poll() is None:
                with contextlib.suppress(OSError):
                    proc.kill()
        _wait_locked(proc, lock, _KILL_WAIT_SECONDS)


def run_streaming(
    argv: Sequence[str],
    *,
    timeout: float,
    on_record: Callable[[str], None],
    cwd: str | os.PathLike[str] | None = None,
    env: Mapping[str, str] | None = None,
    stdin: int | IO[Any] | None = subprocess.DEVNULL,
    max_capture_bytes: int = DEFAULT_MAX_CAPTURE_BYTES,
) -> StreamingResult:
    """Run ``argv``, passing every stdout/stderr record to ``on_record`` as it arrives.

    Raises ``subprocess.TimeoutExpired`` (after terminating the child) when ``timeout``
    elapses, and lets ``OSError`` from process creation propagate, like ``subprocess.run``.
    """
    if not (isinstance(timeout, int | float) and not isinstance(timeout, bool)) or not (
        timeout > 0
    ):
        raise ValueError(f"timeout must be a positive number, got {timeout!r}")
    if isinstance(max_capture_bytes, bool) or max_capture_bytes <= 0:
        raise ValueError(f"max_capture_bytes must be positive, got {max_capture_bytes!r}")

    emit_lock = threading.Lock()
    callback_failed = False

    def _emit(record: str) -> None:
        nonlocal callback_failed
        if callback_failed:
            return
        with emit_lock:
            try:
                on_record(record)
            except Exception:  # progress parsing must never break the command
                callback_failed = True
                logger.debug("progress callback failed; ignoring further output", exc_info=True)

    out_capture = _TailBuffer(max_capture_bytes)
    err_capture = _TailBuffer(max_capture_bytes)
    stop_event = threading.Event()
    proc_lock = threading.Lock()
    readers: list[threading.Thread] = []
    deadline = time.monotonic() + float(timeout)

    proc = subprocess.Popen(
        list(argv),
        stdin=stdin,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=cwd,
        env=dict(env) if env is not None else None,
        bufsize=0,
    )
    try:
        for stream, capture in ((proc.stdout, out_capture), (proc.stderr, err_capture)):
            reader = threading.Thread(
                target=_drain,
                args=(stream, capture, _RecordSplitter(_emit)),
                kwargs={"deadline": deadline, "stop_event": stop_event},
                name="simbox-stream-reader",
                daemon=True,
            )
            reader.start()
            readers.append(reader)

        rc = _wait_locked(proc, proc_lock, deadline - time.monotonic())
        if rc is None:
            raise subprocess.TimeoutExpired(
                list(argv), timeout, output=out_capture.text(), stderr=err_capture.text()
            )
        # Normal exit: EOF follows immediately. A grandchild holding the pipe open only
        # gets a short grace window before the readers are told to stop.
        drain_until = min(deadline, time.monotonic() + _POST_EXIT_DRAIN_SECONDS)
        for reader in readers:
            reader.join(timeout=max(0.0, drain_until - time.monotonic()))
        stop_event.set()
        for reader in readers:
            reader.join(timeout=1.0)
    except BaseException:
        stop_event.set()
        _terminate(proc, proc_lock)
        for reader in readers:
            reader.join(timeout=1.0)
        if not readers:
            for pipe in (proc.stdout, proc.stderr):
                if pipe is not None:
                    with contextlib.suppress(OSError):
                        pipe.close()
        raise

    return StreamingResult(
        argv,
        rc,
        out_capture.text(),
        err_capture.text(),
        stdout_truncated=out_capture.truncated,
        stderr_truncated=err_capture.truncated,
    )
