"""PATH sanitizing for ``engine install --from-source`` (spaced ``uv run`` venv dirs)."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest

from simbox.doctor import Severity, _check_build_path
from simbox.engine import analyze_build_path, install_engine_from_source
from simbox.errors import EngineInstallError
from simbox.paths import SimboxPaths

_REAL_WHICH = shutil.which


@pytest.fixture(autouse=True)
def _real_which(monkeypatch: pytest.MonkeyPatch) -> None:
    """conftest stubs ``shutil.which``; these tests resolve against temp PATH dirs only."""
    monkeypatch.setattr(shutil, "which", _REAL_WHICH)


def _make_exec(path: Path) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    path.chmod(0o755)
    return path


@pytest.fixture
def spaced_layout(tmp_path: Path) -> dict[str, Path]:
    """A spaced venv bin with python3, plus space-free system and cargo bins."""
    venv_bin = tmp_path / "My Projects" / "simbox" / ".venv" / "bin"
    sys_bin = tmp_path / "usr" / "bin"
    cargo_bin = tmp_path / "home" / ".cargo" / "bin"
    _make_exec(venv_bin / "python3")
    _make_exec(venv_bin / "simbox")
    _make_exec(sys_bin / "python3")
    _make_exec(sys_bin / "git")
    _make_exec(sys_bin / "bash")
    _make_exec(cargo_bin / "cargo")
    return {"venv_bin": venv_bin, "sys_bin": sys_bin, "cargo_bin": cargo_bin}


def _join(*parts: Path | str) -> str:
    return os.pathsep.join(str(p) for p in parts)


class TestAnalyzeBuildPath:
    def test_drops_spaced_venv_and_keeps_other_entries_in_order(
        self, spaced_layout: dict[str, Path]
    ) -> None:
        raw = _join(spaced_layout["venv_bin"], spaced_layout["cargo_bin"], spaced_layout["sys_bin"])
        analysis = analyze_build_path({"PATH": raw})
        assert analysis.changed is True
        assert analysis.dropped_entries == (str(spaced_layout["venv_bin"]),)
        assert analysis.sanitized_path == _join(
            spaced_layout["cargo_bin"], spaced_layout["sys_bin"]
        )
        assert analysis.lost_tools == ()

    def test_reports_python3_lost_when_only_in_spaced_dir(
        self, spaced_layout: dict[str, Path], tmp_path: Path
    ) -> None:
        empty_bin = tmp_path / "empty-bin"
        empty_bin.mkdir()
        raw = _join(spaced_layout["venv_bin"], spaced_layout["cargo_bin"], empty_bin)
        analysis = analyze_build_path({"PATH": raw})
        assert analysis.lost_tools == ("python3",)

    def test_reports_cargo_lost_when_only_in_spaced_dir(self, tmp_path: Path) -> None:
        spaced_cargo = _make_exec(tmp_path / "My Tools" / "cargo").parent
        sys_bin = _make_exec(tmp_path / "usr" / "bin" / "python3").parent
        analysis = analyze_build_path({"PATH": _join(spaced_cargo, sys_bin)})
        assert analysis.lost_tools == ("cargo",)

    def test_tool_missing_everywhere_is_not_reported_as_lost(self, tmp_path: Path) -> None:
        spaced = tmp_path / "a dir"
        spaced.mkdir()
        analysis = analyze_build_path({"PATH": _join(spaced)}, required_tools=("cargo",))
        assert analysis.dropped_entries == (str(spaced),)
        assert analysis.lost_tools == ()

    def test_clean_path_is_unchanged(self, spaced_layout: dict[str, Path]) -> None:
        raw = _join(spaced_layout["sys_bin"], "", spaced_layout["cargo_bin"])
        analysis = analyze_build_path({"PATH": raw})
        assert analysis.changed is False
        assert analysis.sanitized_path == raw

    def test_missing_path_is_noop(self) -> None:
        analysis = analyze_build_path({})
        assert analysis.original_path is None
        assert analysis.changed is False

    def test_tab_and_control_chars_are_dropped(self, tmp_path: Path) -> None:
        analysis = analyze_build_path({"PATH": _join("/usr/bin", "/opt/a\tb", "/opt/c\x01d")})
        assert analysis.dropped_entries == ("/opt/a\tb", "/opt/c\x01d")
        assert analysis.sanitized_path == "/usr/bin"


def _fake_run_factory(
    paths: SimboxPaths, calls: list[tuple[list[str], dict[str, str] | None]]
) -> object:
    def fake_run(
        cmd: list[str],
        *,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
        timeout: float = 300.0,
    ) -> subprocess.CompletedProcess[str]:
        calls.append((cmd, env))
        if cmd[1] == "clone":
            script = paths.engine_source_dir / "scripts" / "install-ctl.sh"
            script.parent.mkdir(parents=True, exist_ok=True)
            script.write_text("#!/bin/bash\nexit 0\n", encoding="utf-8")
        return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="", stderr="")

    return fake_run


class TestInstallFromSourceBuildPath:
    def test_install_script_env_drops_spaced_venv_and_unsafe_python(
        self,
        tmp_path: Path,
        spaced_layout: dict[str, Path],
        monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        monkeypatch.setenv("HOME", str(tmp_path / "home"))
        monkeypatch.setenv(
            "PATH",
            _join(spaced_layout["venv_bin"], spaced_layout["cargo_bin"], spaced_layout["sys_bin"]),
        )
        monkeypatch.setenv("PYTHON", str(spaced_layout["venv_bin"] / "python3"))
        monkeypatch.setenv("VIRTUAL_ENV", str(spaced_layout["venv_bin"].parent))
        paths = SimboxPaths(home=tmp_path / "simbox")
        calls: list[tuple[list[str], dict[str, str] | None]] = []

        with (
            patch("simbox.engine.platform.system", return_value="Linux"),
            patch("simbox.engine.platform.machine", return_value="x86_64"),
            patch("simbox.engine._ensure_free_disk_space"),
            patch("simbox.engine._run_checked", side_effect=_fake_run_factory(paths, calls)),
        ):
            install_engine_from_source(paths, ref="master", optimize_tcg=False)

        install_cmd, install_env = calls[-1]
        assert install_cmd[-1] == "--yes"
        assert install_env is not None
        assert install_env["PATH"] == _join(spaced_layout["cargo_bin"], spaced_layout["sys_bin"])
        assert "PYTHON" not in install_env
        # Unrelated variables are passed through untouched.
        assert install_env["VIRTUAL_ENV"] == str(spaced_layout["venv_bin"].parent)
        assert install_env["REIMS_INSTALL_SKIP_HOST_CHECKS"] == "1"

    def test_fails_before_cloning_when_python3_only_in_spaced_dir(
        self,
        tmp_path: Path,
        spaced_layout: dict[str, Path],
        monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        tools_bin = tmp_path / "tools"
        _make_exec(tools_bin / "git")
        _make_exec(tools_bin / "bash")
        monkeypatch.setenv("HOME", str(tmp_path / "home"))
        monkeypatch.setenv(
            "PATH", _join(spaced_layout["venv_bin"], spaced_layout["cargo_bin"], tools_bin)
        )
        paths = SimboxPaths(home=tmp_path / "simbox")
        calls: list[tuple[list[str], dict[str, str] | None]] = []

        with (
            patch("simbox.engine._ensure_free_disk_space"),
            patch("simbox.engine._run_checked", side_effect=_fake_run_factory(paths, calls)),
            pytest.raises(EngineInstallError, match="python3") as excinfo,
        ):
            install_engine_from_source(paths, ref="master")

        assert calls == []
        assert excinfo.value.hint is not None
        assert "without spaces" in excinfo.value.hint


class TestDoctorBuildPathCheck:
    def test_ok_when_path_is_clean(
        self, spaced_layout: dict[str, Path], monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv("PATH", _join(spaced_layout["sys_bin"], spaced_layout["cargo_bin"]))
        check = _check_build_path()
        assert check.severity is Severity.OK
        assert check.name == "build_path"

    def test_ok_with_detail_when_spaced_entries_are_redundant(
        self, spaced_layout: dict[str, Path], monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv(
            "PATH",
            _join(spaced_layout["venv_bin"], spaced_layout["sys_bin"], spaced_layout["cargo_bin"]),
        )
        check = _check_build_path()
        assert check.severity is Severity.OK
        assert "My Projects" in (check.detail or "")

    def test_warns_when_tool_only_in_spaced_dir(
        self, spaced_layout: dict[str, Path], monkeypatch: pytest.MonkeyPatch
    ) -> None:
        monkeypatch.setenv("PATH", _join(spaced_layout["venv_bin"], spaced_layout["cargo_bin"]))
        check = _check_build_path()
        assert check.severity is Severity.WARN
        assert "python3" in check.summary
        assert check.fix_hint is not None
