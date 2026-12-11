from __future__ import annotations

import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest

from simbox import progress, streaming
from simbox.engine import _run_checked, _source_build_env, _SourceBuildProgress
from simbox.errors import SubprocessError
from simbox.x86sim import _parse_curl_size, _RuntimeFetchProgress


def _py(code: str) -> list[str]:
    return [sys.executable, "-c", code]


class TestRunStreaming:
    def test_records_split_on_cr_and_lf_and_output_captured(self) -> None:
        records: list[str] = []
        code = (
            "import sys\n"
            "sys.stdout.write('a\\nb\\rc\\r\\nd')\n"
            "sys.stdout.flush()\n"
            "sys.stderr.write('err-line\\n')\n"
        )
        res = streaming.run_streaming(_py(code), timeout=10.0, on_record=records.append)
        assert res.returncode == 0
        assert res.stdout == "a\nb\rc\r\nd"
        assert res.stderr == "err-line\n"
        assert sorted(records) == sorted(["a", "b", "c", "d", "err-line"])
        assert not res.stdout_truncated and not res.stderr_truncated

    def test_records_arrive_while_child_still_runs(self) -> None:
        first_seen = threading.Event()

        def on_record(record: str) -> None:
            if record == "first":
                first_seen.set()

        code = (
            "import sys, time\n"
            "print('first', flush=True)\n"
            "time.sleep(0.5)\n"
            "print('second', flush=True)\n"
        )
        started = time.monotonic()
        waiter = threading.Thread(target=lambda: first_seen.wait(5.0), daemon=True)
        waiter.start()
        res = streaming.run_streaming(_py(code), timeout=10.0, on_record=on_record)
        waiter.join()
        assert res.returncode == 0
        assert first_seen.is_set()
        assert time.monotonic() - started >= 0.5

    def test_nonzero_exit_and_tail_truncation(self) -> None:
        code = "import sys\nsys.stdout.write('x' * 5000 + 'END')\nsys.exit(3)\n"
        res = streaming.run_streaming(
            _py(code), timeout=10.0, on_record=lambda _r: None, max_capture_bytes=100
        )
        assert res.returncode == 3
        assert res.stdout_truncated
        assert len(res.stdout) == 100
        assert res.stdout.endswith("END")

    def test_overlong_record_dropped_but_capture_kept(self) -> None:
        records: list[str] = []
        code = "import sys\nsys.stdout.write('y' * 40000 + '\\nshort\\n')\n"
        res = streaming.run_streaming(_py(code), timeout=10.0, on_record=records.append)
        assert records == ["short"]
        assert len(res.stdout) == 40000 + len("\nshort\n")

    def test_timeout_kills_child_and_raises(self, tmp_path: Path) -> None:
        marker = tmp_path / "still-running"
        code = (
            "import signal, sys, time\n"
            "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
            "print('waiting', flush=True)\n"
            f"time.sleep(30)\nopen({str(marker)!r}, 'w').close()\n"
        )
        started = time.monotonic()
        with pytest.raises(subprocess.TimeoutExpired) as excinfo:
            streaming.run_streaming(_py(code), timeout=0.5, on_record=lambda _r: None)
        # SIGTERM is ignored, so this also proves the SIGKILL escalation.
        assert time.monotonic() - started < 10.0
        assert "waiting" in (excinfo.value.output or "")
        assert not marker.exists()

    def test_broken_callback_never_breaks_command(self) -> None:
        calls: list[str] = []

        def on_record(record: str) -> None:
            calls.append(record)
            raise RuntimeError("parser bug")

        code = "print('one'); print('two'); print('three')"
        res = streaming.run_streaming(_py(code), timeout=10.0, on_record=on_record)
        assert res.returncode == 0
        assert res.stdout.splitlines() == ["one", "two", "three"]
        assert calls == ["one"]

    def test_grandchild_holding_pipe_does_not_hang(self) -> None:
        code = (
            "import subprocess, sys\n"
            "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(20)'])\n"
            "print('parent done', flush=True)\n"
        )
        started = time.monotonic()
        res = streaming.run_streaming(_py(code), timeout=15.0, on_record=lambda _r: None)
        assert res.returncode == 0
        assert "parent done" in res.stdout
        assert time.monotonic() - started < 8.0

    @pytest.mark.parametrize("bad", [0, -1, float("nan"), True])
    def test_rejects_bad_timeout(self, bad: float) -> None:
        with pytest.raises(ValueError):
            streaming.run_streaming(_py("pass"), timeout=bad, on_record=lambda _r: None)

    def test_missing_binary_raises_oserror(self, tmp_path: Path) -> None:
        with pytest.raises(OSError):
            streaming.run_streaming(
                [str(tmp_path / "nope")], timeout=5.0, on_record=lambda _r: None
            )


class TestTidyOutput:
    def test_collapses_redraws_and_blank_lines(self) -> None:
        text = (
            "   Compiling a v1\n"
            "    Building [=>  ] 1/3: a\r    Building [==> ] 2/3: b\r\n"
            "\n"
            "error: linker failed\n"
        )
        assert streaming.tidy_output(text) == (
            "   Compiling a v1\n    Building [==> ] 2/3: b\nerror: linker failed"
        )

    def test_keeps_tail_with_marker(self) -> None:
        text = "\n".join(f"line {i}" for i in range(10))
        assert streaming.tidy_output(text, max_lines=3) == (
            "[... 7 earlier lines omitted ...]\nline 7\nline 8\nline 9"
        )

    def test_empty(self) -> None:
        assert streaming.tidy_output("") == ""
        assert streaming.tidy_output("\r\r\n  \n") == ""


class TestRunCheckedStreaming:
    def test_streams_and_reports_failure_tail(self) -> None:
        records: list[str] = []
        code = "import sys\nprint('step 1', flush=True)\nsys.stderr.write('boom\\n')\nsys.exit(2)\n"
        with pytest.raises(SubprocessError) as excinfo:
            _run_checked(_py(code), timeout=10.0, on_output=records.append)
        assert "step 1" in records
        assert excinfo.value.returncode == 2
        assert "boom" in excinfo.value.message

    def test_failure_detail_has_no_progress_redraws(self) -> None:
        code = (
            "import sys\n"
            "for i in range(500):\n"
            "    sys.stderr.write(f'    Building [=>] {i}/500\\r')\n"
            "sys.stderr.write('\\nerror: could not compile `x`\\n')\n"
            "sys.exit(101)\n"
        )
        with pytest.raises(SubprocessError) as excinfo:
            _run_checked(_py(code), timeout=10.0, on_output=lambda _r: None)
        message = excinfo.value.message
        assert message.endswith("    Building [=>] 499/500\nerror: could not compile `x`")
        assert "Building [=>] 0/500" not in message

    def test_timeout_translates_to_subprocess_error(self) -> None:
        with pytest.raises(SubprocessError, match="timed out"):
            _run_checked(_py("import time; time.sleep(30)"), timeout=0.3, on_output=print)


class TestSourceBuildProgress:
    def test_phases_ninja_and_cargo(self, monkeypatch: pytest.MonkeyPatch) -> None:
        seen: list[str] = []
        monkeypatch.setattr(progress, "update", seen.append)
        parser = _SourceBuildProgress()
        for record in [
            "\x1b[1m==> Building the library (cargo xtask dist --platform vulkan)\x1b[0m",
            "   Compiling serde v1.0.200",
            "    Building [=======>          ] 120/480: serde, tokio",
            "\x1b[1m==> Building QEMU\x1b[0m",
            "[1234/4567] Compiling C object libqemu.a.p/foo.c.o",
            "[9/0] bogus",
            "[5/4] bogus",
            "random noise",
            "",
        ]:
            parser(record)
        assert seen == [
            "Building the library",
            "Building the library: compiling serde",
            "Building the library 25% (120/480)",
            "Building QEMU",
            "Building QEMU 27% (1234/4567)",
        ]

    def test_build_env_forces_cargo_bar_unless_user_set(self) -> None:
        env = _source_build_env({"PATH": "/usr/bin"})
        assert env["CARGO_TERM_PROGRESS_WHEN"] == "always"
        assert env["CARGO_TERM_PROGRESS_WIDTH"] == "100"
        user = _source_build_env({"CARGO_TERM_PROGRESS_WHEN": "never"})
        assert user["CARGO_TERM_PROGRESS_WHEN"] == "never"


class TestRuntimeFetchProgress:
    @pytest.mark.parametrize(
        ("token", "expected"),
        [
            ("512", 512),
            ("4096k", 4096 * 1024),
            ("1.5G", int(1.5 * (1 << 30))),
            ("--", None),
            ("1e9", None),
            ("١٢", None),
            ("", None),
        ],
    )
    def test_parse_curl_size(self, token: str, expected: int | None) -> None:
        assert _parse_curl_size(token) == expected

    def test_curl_8_23_meter_with_blank_time_left(self, monkeypatch: pytest.MonkeyPatch) -> None:
        # Captured from curl 8.23.0: "Time Left" is blank at 99-100%, giving 11 fields.
        seen: list[str] = []
        monkeypatch.setattr(progress, "update", seen.append)
        parser = _RuntimeFetchProgress("24R362")
        for record in [
            "  % Total    % Received % Xferd  Average Speed  Time    Time    Time   Current",
            "                                 Dload  Upload  Total   Spent   Left   Speed",
            "  0      0   0      0   0      0      0      0                              0",
            " 24 28.60M  24  7.14M   0      0  7.06M      0   00:04   00:01   00:03  7.06M",
            " 99 28.60M  99 28.58M   0      0  6.23M      0   00:04   00:04          6.23M",
            "100 28.60M 100 28.60M   0      0  5.99M      0   00:04   00:04          6.23M",
        ]:
            parser(record)
        assert seen[0] == "downloading 24% (7.1 MiB/28.6 MiB) ETA 00:03"
        assert seen[1] == "downloading 99% (28.6 MiB/28.6 MiB)"
        assert seen[2] == "downloading 100% (28.6 MiB/28.6 MiB)"
        assert seen[3] == "decrypting and unpacking runtime 24R362"

    def test_rounded_sizes_never_show_done_early(self, monkeypatch: pytest.MonkeyPatch) -> None:
        seen: list[str] = []
        monkeypatch.setattr(progress, "update", seen.append)
        parser = _RuntimeFetchProgress("b")
        parser(" 99 10.2G  99 10.2G    0     0  50.0M      0  0:03:29  0:03:28  0:00:01 51.0M")
        assert seen == ["downloading 99% (10.2 GiB/10.2 GiB) ETA 0:00:01"]

    def test_non_meter_digit_lines_ignored(self, monkeypatch: pytest.MonkeyPatch) -> None:
        seen: list[str] = []
        monkeypatch.setattr(progress, "update", seen.append)
        parser = _RuntimeFetchProgress("b")
        for record in ["2026 files unpacked", "250 abc 3 def", "101 1G 101 1G"]:
            parser(record)
        assert seen == []

    def test_meter_resume_and_unpack(self, monkeypatch: pytest.MonkeyPatch) -> None:
        seen: list[str] = []
        monkeypatch.setattr(progress, "update", seen.append)
        parser = _RuntimeFetchProgress("24B91016s")
        for record in [
            "iOS 27.2 (24B91016s): 8.9 GB from https://example.invalid/r.aar",
            "** Resuming transfer from byte position 1073741824",
            "  % Total    % Received % Xferd  Average Speed   Time    Time     Time  Current",
            "                                 Dload  Upload   Total   Spent    Left  Speed",
            " 50 2048M   50 1024M    0     0  50.0M      0  0:00:40  0:00:20  0:00:20 51.0M",
            "100 2048M  100 2048M    0     0  50.0M      0  0:00:40  0:00:40 --:--:-- 51.0M",
            "decrypting...",
        ]:
            parser(record)
        assert seen[0] == "downloading 66% (2.0 GiB/3.0 GiB) ETA 0:00:20"
        assert seen[1] == "downloading 100% (3.0 GiB/3.0 GiB)"
        assert seen[2:] == ["decrypting and unpacking runtime 24B91016s"] * 2


class TestAuthPromptDetection:
    @staticmethod
    def _proc(root: Path, pid: int, comm: str, ppid: int) -> None:
        d = root / str(pid)
        d.mkdir()
        (d / "stat").write_bytes(f"{pid} ({comm}) S {ppid} {pid} {pid} 0".encode())

    def test_waiting_sudo_under_us_holds_spinner(self, tmp_path: Path) -> None:
        self._proc(tmp_path, 100, "python3", 1)
        self._proc(tmp_path, 200, "bash", 100)
        self._proc(tmp_path, 300, "sudo", 200)
        (tmp_path / "self").mkdir()
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is True

    def test_authenticated_sudo_with_child_does_not_hold(self, tmp_path: Path) -> None:
        self._proc(tmp_path, 100, "python3", 1)
        self._proc(tmp_path, 300, "sudo", 100)
        self._proc(tmp_path, 301, "pacman", 300)
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is False

    def test_unrelated_sudo_and_weird_names(self, tmp_path: Path) -> None:
        self._proc(tmp_path, 100, "python3", 1)
        self._proc(tmp_path, 400, "sudo", 1)  # someone else's sudo
        self._proc(tmp_path, 500, "evil) S 100 (sudo", 100)  # comm with parens
        (tmp_path / "600").mkdir()  # unreadable/missing stat
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is False

    @staticmethod
    def _kids(root: Path, pid: int, children: list[int]) -> None:
        task = root / str(pid) / "task" / str(pid)
        task.mkdir(parents=True, exist_ok=True)
        (task / "children").write_text("".join(f"{c} " for c in children))

    def test_fast_children_walk(self, tmp_path: Path) -> None:
        self._proc(tmp_path, 100, "python3", 1)
        self._proc(tmp_path, 200, "bash", 100)
        self._proc(tmp_path, 300, "sudo", 200)
        self._proc(tmp_path, 900, "sudo", 1)  # not ours: never visited by the walk
        self._kids(tmp_path, 100, [200])
        self._kids(tmp_path, 200, [300])
        self._kids(tmp_path, 300, [])
        self._kids(tmp_path, 900, [])
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is True
        # Authenticated: sudo now has a child, so nothing is waiting on the terminal.
        self._proc(tmp_path, 301, "pacman", 300)
        self._kids(tmp_path, 300, [301])
        self._kids(tmp_path, 301, [])
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is False

    def test_fast_walk_survives_cycles(self, tmp_path: Path) -> None:
        self._proc(tmp_path, 100, "python3", 1)
        self._proc(tmp_path, 200, "bash", 100)
        self._kids(tmp_path, 100, [200])
        self._kids(tmp_path, 200, [100])
        assert progress.auth_prompt_pending(100, proc_root=str(tmp_path)) is False

    def test_real_proc_does_not_report_prompt_for_this_test(self) -> None:
        assert progress.auth_prompt_pending() is False

    def test_missing_proc_root(self, tmp_path: Path) -> None:
        assert progress.auth_prompt_pending(1, proc_root=str(tmp_path / "none")) is False
