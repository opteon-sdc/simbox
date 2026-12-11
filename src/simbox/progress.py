"""Lightweight terminal activity indicator for long-running CLI commands.

The spinner is drawn on stderr only when stderr is an interactive terminal, so
``--json`` output, pipes, redirects and CI logs are never polluted. While it is
active, ``sys.stdout``/``sys.stderr`` are wrapped so that any Python-level
output (``print``, ``logging``) first erases the spinner line, and the spinner
never redraws over a partially written line.

Code that hands the terminal to a child process (inherited stdio, e.g. an SSH
tunnel or an interactive x86sim/LLDB session) must wrap that call in
:func:`suspended` so the spinner stays quiet until the child exits.
"""

from __future__ import annotations

import contextlib
import os
import shutil
import sys
import threading
import time
from collections.abc import Iterator, Sequence
from typing import Any, TextIO

__all__ = [
    "Spinner",
    "auth_prompt_pending",
    "command_label",
    "format_bytes",
    "format_elapsed",
    "parse_content_length",
    "progress_enabled",
    "spinner",
    "suspended",
    "transfer_status",
    "update",
]

_UNICODE_FRAMES: tuple[str, ...] = ("⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏")
_ASCII_FRAMES: tuple[str, ...] = ("|", "/", "-", "\\")
_CLEAR_LINE = "\r\x1b[2K"
_DEFAULT_DELAY = 0.3
_DEFAULT_INTERVAL = 0.1
# Fallback (full /proc scan) is ~10 ms, so it is rate-limited; the children walk is not.
_SLOW_AUTH_CHECK_SECONDS = 0.002
_SLOW_AUTH_CHECK_INTERVAL = 0.5
_MAX_DESCENDANTS = 4096
# Programs that may prompt for a password on the controlling terminal (/dev/tty).
_AUTH_PROMPTERS = frozenset({b"sudo", b"doas", b"pkexec", b"su", b"run0"})
_MAX_LABEL_WORDS = 4
_MIN_LABEL_CHARS = 8

_active: Spinner | None = None
_active_lock = threading.Lock()


def _isatty(stream: Any) -> bool:
    try:
        return bool(stream.isatty())
    except (AttributeError, OSError, ValueError):
        return False


def progress_enabled(stream: Any | None = None, *, json_output: bool = False) -> bool:
    """Return True when an activity spinner may be drawn on ``stream`` (default stderr)."""
    if json_output:
        return False
    if os.environ.get("SIMBOX_NO_PROGRESS", "") not in ("", "0"):
        return False
    if os.environ.get("TERM", "") == "dumb":
        return False
    return _isatty(sys.stderr if stream is None else stream)


def _read_proc_stat(proc_root: str, pid: str) -> tuple[bytes, int] | None:
    try:
        with open(f"{proc_root}/{pid}/stat", "rb") as fh:
            data = fh.read(1024)
    except OSError:
        return None
    lparen = data.find(b"(")
    rparen = data.rfind(b")")
    if lparen < 0 or rparen < lparen:
        return None
    fields = data[rparen + 2 :].split()
    if len(fields) < 2 or not fields[1].isdigit():
        return None
    return data[lparen + 1 : rparen], int(fields[1])


def _read_children(proc_root: str, pid: int) -> list[int] | None:
    """Children of ``pid`` from ``/proc/<pid>/task/*/children``; None if unsupported."""
    try:
        tasks = os.listdir(f"{proc_root}/{pid}/task")
    except OSError:
        return None
    kids: list[int] = []
    readable = False
    for tid in tasks:
        try:
            with open(f"{proc_root}/{pid}/task/{tid}/children", "rb") as fh:
                data = fh.read(65536)
        except OSError:
            continue
        readable = True
        kids.extend(int(tok) for tok in data.split() if tok.isdigit())
    return kids if readable else None


def _auth_prompt_pending_fast(root: int, proc_root: str) -> bool | None:
    """Walk only ``root``'s descendants; None when the kernel lacks ``children`` files."""
    first = _read_children(proc_root, root)
    if first is None:
        return None
    stack = list(first)
    seen: set[int] = {root}
    while stack and len(seen) < _MAX_DESCENDANTS:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        kids = _read_children(proc_root, pid) or []
        if not kids:
            parsed = _read_proc_stat(proc_root, str(pid))
            if parsed is not None and parsed[0] in _AUTH_PROMPTERS:
                return True
        stack.extend(kids)
    return False


def auth_prompt_pending(root_pid: int | None = None, *, proc_root: str = "/proc") -> bool:
    """True when a descendant of ``root_pid`` is sudo/doas/... with no child of its own.

    Such a process is most likely waiting for a password on the terminal, so the spinner
    must not draw over its prompt. Once authenticated it forks the real command and stops
    counting. Uses the cheap ``/proc/<pid>/task/*/children`` walk when the kernel offers
    it, else a full ``/proc`` scan. Non-Linux hosts (no ``/proc``) always return False.
    """
    root = os.getpid() if root_pid is None else root_pid
    fast = _auth_prompt_pending_fast(root, proc_root)
    if fast is not None:
        return fast
    try:
        entries = os.listdir(proc_root)
    except OSError:
        return False
    parent_of: dict[int, int] = {}
    prompters: list[int] = []
    for entry in entries:
        if not entry.isdigit():
            continue
        parsed = _read_proc_stat(proc_root, entry)
        if parsed is None:
            continue
        comm, ppid = parsed
        pid = int(entry)
        parent_of[pid] = ppid
        if comm in _AUTH_PROMPTERS:
            prompters.append(pid)
    if not prompters:
        return False
    has_children = set(parent_of.values())
    for pid in prompters:
        if pid in has_children:
            continue
        cursor = parent_of.get(pid)
        for _ in range(64):
            if cursor is None or cursor <= 1:
                break
            if cursor == root:
                return True
            cursor = parent_of.get(cursor)
    return False


def _sanitize(text: str) -> str:
    # Never echo control characters (terminal escape injection via argv).
    return "".join(ch if ch.isprintable() else "?" for ch in text)


def command_label(argv: Sequence[str]) -> str:
    """Build a short human label (``vm start myvm``) from the leading positional argv words."""
    words: list[str] = []
    for token in argv:
        if not token or token.startswith("-"):
            break
        words.append(_sanitize(token))
        if len(words) >= _MAX_LABEL_WORDS:
            break
    return " ".join(words)


def format_elapsed(seconds: float) -> str:
    """Format elapsed seconds as ``7s`` / ``2m05s`` / ``1h02m``."""
    if not seconds > 0:
        return "0s"
    total = int(seconds)
    if total < 60:
        return f"{total}s"
    minutes, secs = divmod(total, 60)
    if minutes < 60:
        return f"{minutes}m{secs:02d}s"
    hours, minutes = divmod(minutes, 60)
    return f"{hours}h{minutes:02d}m"


def _supports_unicode(stream: Any) -> bool:
    encoding = getattr(stream, "encoding", None) or ""
    try:
        "".join(_UNICODE_FRAMES).encode(encoding or "ascii")
    except (LookupError, UnicodeEncodeError):
        return False
    return True


class _GuardedStream:
    """Proxy that erases the spinner line before forwarding writes to the wrapped stream."""

    def __init__(self, owner: Spinner, wrapped: TextIO) -> None:
        self._owner = owner
        self._wrapped = wrapped

    def write(self, data: str) -> int:
        return self._owner._guarded_write(self._wrapped, data)

    def writelines(self, lines: Any) -> None:
        for line in lines:
            self.write(line)

    def __getattr__(self, name: str) -> Any:
        return getattr(self._wrapped, name)


class Spinner:
    """Background-thread spinner drawn on a terminal stream.

    The first frame is delayed by ``delay`` seconds so fast commands print nothing extra.
    """

    def __init__(
        self,
        label: str,
        *,
        stream: TextIO | None = None,
        delay: float | None = None,
        interval: float = _DEFAULT_INTERVAL,
    ) -> None:
        self._stream: TextIO = sys.stderr if stream is None else stream
        self._label = _sanitize(label)
        self._detail = ""
        self._delay = _DEFAULT_DELAY if delay is None else delay
        self._interval = interval
        unicode_ok = _supports_unicode(self._stream)
        self._frames = _UNICODE_FRAMES if unicode_ok else _ASCII_FRAMES
        self._ellipsis = "…" if unicode_ok else "..."
        self._lock = threading.RLock()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._start_time = 0.0
        self._frame_index = 0
        self._drawn = False
        self._at_line_start = True
        self._suspend_depth = 0
        self._auth_hold = False
        self._orig_stdout: TextIO | None = None
        self._orig_stderr: TextIO | None = None
        self._proxy_stdout: _GuardedStream | None = None
        self._proxy_stderr: _GuardedStream | None = None

    # -- lifecycle -----------------------------------------------------------------

    def start(self) -> None:
        if self._thread is not None:
            return
        self._start_time = time.monotonic()
        self._install_proxies()
        self._thread = threading.Thread(target=self._run, name="simbox-progress", daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        thread = self._thread
        if thread is not None and thread is not threading.current_thread():
            thread.join(timeout=1.0)
        with self._lock:
            self._clear_locked()
            self._restore_proxies()
        self._thread = None

    # -- public controls -----------------------------------------------------------

    def update(self, detail: str) -> None:
        """Show ``detail`` (the current step) after the command label; empty clears it."""
        with self._lock:
            self._detail = _sanitize(detail)

    def suspend(self) -> None:
        with self._lock:
            self._suspend_depth += 1
            self._clear_locked()

    def resume(self) -> None:
        with self._lock:
            if self._suspend_depth > 0:
                self._suspend_depth -= 1

    @property
    def elapsed(self) -> float:
        return time.monotonic() - self._start_time if self._start_time else 0.0

    # -- internals -----------------------------------------------------------------

    def _install_proxies(self) -> None:
        self._orig_stderr = sys.stderr
        self._proxy_stderr = _GuardedStream(self, sys.stderr)
        sys.stderr = self._proxy_stderr  # type: ignore[assignment]
        # stdout only shares the screen with the spinner when it is a terminal too.
        if _isatty(sys.stdout):
            self._orig_stdout = sys.stdout
            self._proxy_stdout = _GuardedStream(self, sys.stdout)
            sys.stdout = self._proxy_stdout  # type: ignore[assignment]

    def _restore_proxies(self) -> None:
        if self._proxy_stderr is not None and sys.stderr is self._proxy_stderr:
            sys.stderr = self._orig_stderr  # type: ignore[assignment]
        if self._proxy_stdout is not None and sys.stdout is self._proxy_stdout:
            sys.stdout = self._orig_stdout  # type: ignore[assignment]
        self._proxy_stderr = None
        self._proxy_stdout = None

    def _guarded_write(self, target: TextIO, data: str) -> int:
        with self._lock:
            if data:
                self._clear_locked()
            written = target.write(data)
            if data:
                self._at_line_start = data.endswith("\n")
            return written

    def _clear_locked(self) -> None:
        if not self._drawn:
            return
        try:
            self._stream.write(_CLEAR_LINE)
            self._stream.flush()
        except (OSError, ValueError):
            pass
        self._drawn = False

    def _render_line(self) -> str:
        frame = self._frames[self._frame_index % len(self._frames)]
        self._frame_index += 1
        elapsed = format_elapsed(self.elapsed)
        label = self._label or "working"
        detail = self._detail
        tail = f"{self._ellipsis} {elapsed}"
        try:
            width = shutil.get_terminal_size(fallback=(80, 24)).columns
        except (OSError, ValueError):
            width = 80
        # Never let the line wrap (a wrapped line cannot be erased with a single \r), and
        # shorten the text rather than the elapsed time when space runs out.
        max_len = max(width - 1, 8)
        room = max_len - len(frame) - 1 - len(tail)
        text = self._fit_text(label, detail, room)
        if room < 1:
            return f"{frame} {text}{tail}"[:max_len]
        return f"{frame} {text[:room]}{tail}"

    def _fit_text(self, label: str, detail: str, room: int) -> str:
        """Join label and detail, shortening the label first: the detail is the live part."""
        if not detail:
            return label
        text = f"{label}: {detail}"
        if len(text) <= room:
            return text
        label_room = room - len(detail) - 2
        if label_room >= _MIN_LABEL_CHARS:
            marker = "…" if self._ellipsis == "…" else "~"
            return f"{label[: label_room - 1]}{marker}: {detail}"
        return detail

    def _draw(self) -> None:
        with self._lock:
            if (
                self._suspend_depth > 0
                or self._auth_hold
                or not self._at_line_start
                or self._stop.is_set()
            ):
                return
            line = self._render_line()
            try:
                self._stream.write(_CLEAR_LINE + line)
                self._stream.flush()
            except (OSError, ValueError):
                self._stop.set()
                return
            self._drawn = True

    def _check_auth_prompt(self) -> None:
        pending = auth_prompt_pending()
        with self._lock:
            self._auth_hold = pending
            if pending and self._drawn:
                # Never erase: the prompt may already sit on this line after the spinner
                # text. Abandon the line instead; the next frame starts a fresh one.
                self._drawn = False

    def _run(self) -> None:
        if self._stop.wait(self._delay):
            return
        next_slow_check = 0.0
        while not self._stop.is_set():
            # Check right before every frame so a password prompt is never drawn over.
            now = time.monotonic()
            if now >= next_slow_check:
                self._check_auth_prompt()
                if time.monotonic() - now > _SLOW_AUTH_CHECK_SECONDS:
                    next_slow_check = now + _SLOW_AUTH_CHECK_INTERVAL
            self._draw()
            if self._stop.wait(self._interval):
                break


@contextlib.contextmanager
def spinner(label: str, *, enabled: bool | None = None) -> Iterator[Spinner | None]:
    """Show an activity spinner for the duration of the block when stderr is a terminal."""
    global _active
    use = progress_enabled() if enabled is None else enabled
    if not use:
        yield None
        return
    spin = Spinner(label)
    with _active_lock:
        if _active is not None:
            # Nested spinners are not supported; the outer one keeps running.
            nested = True
        else:
            nested = False
            _active = spin
    if nested:
        yield None
        return
    spin.start()
    try:
        yield spin
    finally:
        spin.stop()
        with _active_lock:
            if _active is spin:
                _active = None


@contextlib.contextmanager
def suspended() -> Iterator[None]:
    """Pause any active spinner while a child process owns the terminal."""
    spin = _active
    if spin is None:
        yield
        return
    spin.suspend()
    try:
        yield
    finally:
        spin.resume()


def update(detail: str) -> None:
    """Report the current step of a long operation (no-op when no spinner is running).

    Library code can call this freely: it never writes anything when the CLI is not
    showing a spinner (``--json``, pipes, tests, programmatic use).
    """
    spin = _active
    if spin is not None:
        spin.update(detail)


def format_bytes(count: int) -> str:
    """Format a byte count with binary units (``512 B``, ``12.3 MiB``, ``1.5 GiB``)."""
    value = float(max(count, 0))
    for unit in ("B", "KiB", "MiB", "GiB"):
        if value < 1024.0 or unit == "GiB":
            return f"{int(value)} {unit}" if unit == "B" else f"{value:.1f} {unit}"
        value /= 1024.0
    return f"{value:.1f} GiB"  # pragma: no cover - loop always returns


def parse_content_length(raw: object) -> int | None:
    """Parse an HTTP ``Content-Length`` header strictly; anything odd yields ``None``."""
    if not isinstance(raw, str):
        return None
    text = raw.strip()
    if not text or not text.isascii() or not text.isdigit() or len(text) > 18:
        return None
    value = int(text)
    return value if value > 0 else None


def transfer_status(what: str, done: int, total: int | None) -> str:
    """Build ``downloading X 45% (120.0 MiB/266.7 MiB)`` style step text."""
    if total is not None and total > 0:
        pct = min(int(done * 100 / total), 100)
        return f"{what} {pct}% ({format_bytes(done)}/{format_bytes(total)})"
    return f"{what} ({format_bytes(done)})"
