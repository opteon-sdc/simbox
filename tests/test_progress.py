from __future__ import annotations

import io
import os
import sys

import pytest

from simbox import cli, progress


class _TtyBuffer(io.StringIO):
    def __init__(self, *, tty: bool = True, encoding: str = "utf-8") -> None:
        super().__init__()
        self._tty = tty
        self._encoding = encoding

    def isatty(self) -> bool:
        return self._tty

    @property
    def encoding(self) -> str:  # type: ignore[override]
        return self._encoding


@pytest.fixture(autouse=True)
def _clean_env(monkeypatch: pytest.MonkeyPatch) -> None:
    # Keep the background thread from drawing on its own; tests call _draw() explicitly.
    monkeypatch.setattr(progress, "_DEFAULT_DELAY", 3600.0)
    monkeypatch.delenv("SIMBOX_NO_PROGRESS", raising=False)
    monkeypatch.setenv("TERM", "xterm-256color")


def test_command_label_stops_at_options_and_sanitizes() -> None:
    assert progress.command_label(["vm", "start", "myvm", "--json"]) == "vm start myvm"
    assert progress.command_label(["--json", "doctor"]) == ""
    assert progress.command_label(["a", "b", "c", "d", "e"]) == "a b c d"
    assert progress.command_label(["vm", "start", "evil\x1b]0;pwn\x07"]) == "vm start evil?]0;pwn?"


@pytest.mark.parametrize(
    ("seconds", "expected"),
    [
        (0.0, "0s"),
        (-1.0, "0s"),
        (float("nan"), "0s"),
        (7.9, "7s"),
        (125.0, "2m05s"),
        (3725.0, "1h02m"),
    ],
)
def test_format_elapsed(seconds: float, expected: str) -> None:
    assert progress.format_elapsed(seconds) == expected


def test_progress_enabled_rules(monkeypatch: pytest.MonkeyPatch) -> None:
    tty = _TtyBuffer()
    assert progress.progress_enabled(tty)
    assert not progress.progress_enabled(tty, json_output=True)
    assert not progress.progress_enabled(_TtyBuffer(tty=False))
    monkeypatch.setenv("SIMBOX_NO_PROGRESS", "1")
    assert not progress.progress_enabled(tty)
    monkeypatch.setenv("SIMBOX_NO_PROGRESS", "0")
    assert progress.progress_enabled(tty)
    monkeypatch.setenv("TERM", "dumb")
    assert not progress.progress_enabled(tty)


def test_draw_clear_and_guarded_writes(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    out = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    monkeypatch.setattr(sys, "stdout", out)
    spin = progress.Spinner("vm start demo", stream=term, delay=3600.0)
    spin.start()
    try:
        assert sys.stderr is not term
        assert sys.stdout is not out
        spin._draw()
        assert term.getvalue().startswith("\r\x1b[2K⠋ vm start demo… ")

        print("hello")
        # The spinner line is erased before stdout output lands.
        assert term.getvalue().endswith("\r\x1b[2K")
        assert out.getvalue() == "hello\n"

        # A partial line suppresses redraw until it is terminated.
        before = term.getvalue()
        sys.stdout.write("partial")
        spin._draw()
        assert term.getvalue() == before
        sys.stdout.write(" done\n")
        spin._draw()
        assert term.getvalue() != before
    finally:
        spin.stop()
    assert sys.stderr is term
    assert sys.stdout is out
    assert term.getvalue().endswith("\r\x1b[2K")


def test_suspend_blocks_drawing(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    with progress.spinner("native serve", enabled=True) as spin:
        assert spin is not None
        with progress.suspended():
            spin._draw()
            assert term.getvalue() == ""
        spin._draw()
        assert "native serve" in term.getvalue()
        progress.update("new label")
        spin._draw()
        assert "new label" in term.getvalue()
    assert progress._active is None


def test_ascii_fallback_and_width_truncation(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer(encoding="ascii")
    monkeypatch.setattr(sys, "stderr", term)
    monkeypatch.setattr(
        progress.shutil, "get_terminal_size", lambda fallback: os.terminal_size((20, 24))
    )
    spin = progress.Spinner("x" * 100, stream=term, delay=3600.0)
    spin.start()
    try:
        spin._draw()
    finally:
        spin.stop()
    drawn = term.getvalue().split("\r\x1b[2K")[1]
    assert drawn.startswith("| xxx")
    assert len(drawn) == 19
    drawn.encode("ascii")


def test_nested_spinner_is_noop() -> None:
    with progress.spinner("outer", enabled=True) as outer:
        with progress.spinner("inner", enabled=True) as inner:
            assert outer is not None
            assert inner is None
        assert progress._active is outer
    assert progress._active is None


def test_spinner_disabled_yields_none() -> None:
    with progress.spinner("x", enabled=False) as spin:
        assert spin is None
    assert progress._active is None


def test_main_skips_spinner_for_json(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    seen: list[bool] = []
    real_spinner = progress.spinner

    def _spy(label: str, *, enabled: bool | None = None):  # type: ignore[no-untyped-def]
        seen.append(bool(enabled))
        return real_spinner(label, enabled=enabled)

    monkeypatch.setattr(progress, "spinner", _spy)
    assert cli.main(["profiles", "list", "--json"]) == 0
    assert cli.main(["profiles", "list"]) == 0
    assert seen == [False, True]
    assert sys.stderr is term
    assert progress._active is None


def test_main_restores_streams_on_error(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)

    def _boom(args):  # type: ignore[no-untyped-def]
        raise cli.SimboxError("kaput", hint="try again")

    monkeypatch.setattr(cli, "_handle_command", _boom)
    assert cli.main(["version"]) == 1
    assert sys.stderr is term
    assert "error: kaput" in term.getvalue()
    assert progress._active is None


def test_format_bytes() -> None:
    assert progress.format_bytes(-5) == "0 B"
    assert progress.format_bytes(512) == "512 B"
    assert progress.format_bytes(1536) == "1.5 KiB"
    assert progress.format_bytes(266 * 1024 * 1024) == "266.0 MiB"
    assert progress.format_bytes(3 * 1024**4) == "3072.0 GiB"


@pytest.mark.parametrize(
    ("raw", "expected"),
    [
        ("1024", 1024),
        (" 42 ", 42),
        ("0", None),
        ("-1", None),
        ("1e3", None),
        ("١٢٣", None),  # Unicode digits must not parse
        ("9" * 19, None),
        ("", None),
        (None, None),
        (1024, None),
    ],
)
def test_parse_content_length(raw: object, expected: int | None) -> None:
    assert progress.parse_content_length(raw) == expected


def test_transfer_status() -> None:
    assert (
        progress.transfer_status("downloading x", 512 * 1024, 1024 * 1024)
        == "downloading x 50% (512.0 KiB/1.0 MiB)"
    )
    assert progress.transfer_status("downloading x", 2048, None) == "downloading x (2.0 KiB)"
    # A server sending more than it announced never shows >100%.
    assert progress.transfer_status("d", 3000, 1000).startswith("d 100% ")


def test_update_is_noop_without_active_spinner() -> None:
    assert progress._active is None
    progress.update("nothing listens")


def test_detail_rendering_shortens_label_before_detail(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    width = [100]
    monkeypatch.setattr(
        progress.shutil, "get_terminal_size", lambda fallback: os.terminal_size((width[0], 24))
    )

    def last_line() -> str:
        return term.getvalue().split("\r\x1b[2K")[-1]

    with progress.spinner("native runtime fetch 24R362", enabled=True) as spin:
        assert spin is not None
        progress.update("downloading 21% (799.5 MiB/3.5 GiB) ETA 0:01:00")
        # Fits: full label and detail.
        spin._draw()
        assert last_line() == (
            "⠋ native runtime fetch 24R362: downloading 21% (799.5 MiB/3.5 GiB) ETA 0:01:00… 0s"
        )
        # Tight: the label is shortened, the live detail and elapsed time survive.
        width[0] = 70
        spin._draw()
        line = last_line()
        assert line == "⠙ native runtim…: downloading 21% (799.5 MiB/3.5 GiB) ETA 0:01:00… 0s"
        assert len(line) == 69
        # Very tight: the label is dropped, the detail is cut, elapsed still shown.
        width[0] = 40
        spin._draw()
        line = last_line()
        assert line.startswith("⠹ downloading 21% (")
        assert line.endswith("… 0s")
        assert len(line) == 39
        progress.update("")
        spin._draw()
        assert last_line().startswith("⠸ native runtime fetch 24R362… ")


class _FakeResp:
    def __init__(self, payload: bytes, headers: dict[str, str]) -> None:
        self._buf = io.BytesIO(payload)
        self.headers = headers

    def read(self, size: int) -> bytes:
        return self._buf.read(min(size, 4))


def test_read_bounded_stream_reports_download_progress(monkeypatch: pytest.MonkeyPatch) -> None:
    from simbox import engine

    seen: list[str] = []
    monkeypatch.setattr(progress, "update", seen.append)
    sink = io.BytesIO()
    engine._read_bounded_stream(
        _FakeResp(b"0123456789", {"Content-Length": "10"}),
        max_bytes=100,
        deadline=float("inf"),
        url="https://example.invalid/x",
        sink=sink,
        progress_what="downloading x",
    )
    assert sink.getvalue() == b"0123456789"
    assert seen[0] == "downloading x 0% (0 B/10 B)"
    assert seen[-1] == "downloading x 100% (10 B/10 B)"
    assert len(seen) == 4

    seen.clear()
    engine._read_bounded_stream(
        _FakeResp(b"abc", {}),
        max_bytes=100,
        deadline=float("inf"),
        url="https://example.invalid/x",
        sink=io.BytesIO(),
    )
    assert seen == []


def test_spinner_hides_while_password_prompt_pending(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    pending = [False]
    monkeypatch.setattr(progress, "auth_prompt_pending", lambda: pending[0])
    with progress.spinner("engine install", enabled=True) as spin:
        assert spin is not None
        spin._draw()
        assert "engine install" in term.getvalue()

        pending[0] = True
        before = term.getvalue()
        spin._check_auth_prompt()
        # Nothing is written: the prompt may already be on the line, so it must survive.
        assert term.getvalue() == before
        term.write("[sudo] password for user: ")
        held = term.getvalue()
        spin._draw()
        assert term.getvalue() == held

        # The user answers the prompt (the newline comes from their Enter key).
        term.write("\n")
        pending[0] = False
        spin._check_auth_prompt()
        spin._draw()
        assert "engine install" in term.getvalue()[len(held) + 1 :]
        assert "[sudo] password for user: \n" in term.getvalue()


def test_stopping_while_prompt_pending_keeps_prompt(monkeypatch: pytest.MonkeyPatch) -> None:
    term = _TtyBuffer()
    monkeypatch.setattr(sys, "stderr", term)
    monkeypatch.setattr(progress, "auth_prompt_pending", lambda: True)
    spin = progress.Spinner("engine install", stream=term, delay=3600.0)
    spin.start()
    spin._draw()
    spin._check_auth_prompt()
    term.write("[sudo] password for user: ")
    held = term.getvalue()
    spin.stop()
    assert term.getvalue() == held
