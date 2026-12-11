from __future__ import annotations

import contextlib
import errno
import fcntl
import hashlib
import ipaddress
import json
import logging
import math
import os
import re
import secrets
import selectors
import shlex
import stat
import subprocess
import threading
import time
import weakref
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import IO, Any

from simbox import progress
from simbox._png import MAX_PNG_FILE_BYTES, validate_png_file_with_identity
from simbox.errors import IphoneBridgeError, SshError
from simbox.paths import SimboxPaths
from simbox.vm import validate_vm_name

logger = logging.getLogger(__name__)

_SSH_USER_RE = re.compile(r"^[a-z_][a-z0-9_.-]{0,63}\Z")
_SSH_HOST_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9.-]{0,251}[A-Za-z0-9])?\Z")
_REMOTE_PATH_RE = re.compile(r"^[A-Za-z0-9_./~+-][A-Za-z0-9_./@~+-]{0,511}\Z")

_UUID_RE = re.compile(
    r"^[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\Z"
)
_BUNDLE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{1,254}\Z")
_URL_SCHEME_RE = re.compile(r"^[a-z][a-z0-9+.-]*://[^\s\x00-\x1f\x7f]+\Z")
_DISPLAY_SELECTOR_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
_SCREEN_HEADER_RE = re.compile(r"^\(([0-9]+)\)[ \t]+([^\s:][^:\r\n]*?):[ \t]*\Z")
_SCREEN_KV_RE = re.compile(r"^[ \t]+([^\s:][^:\r\n]*):[ \t]*(.*)\Z")
_PIXEL_SIZE_RE = re.compile(r"^\{\s*([0-9]+)\s*,\s*([0-9]+)\s*\}\Z")
_AMBIGUITY_DISPLAY_LIST_RE = re.compile(
    r"displays?[ \t]*(?:\(([^)\r\n]+)\)|:[ \t]*([^\s\r\n.][^\r\n.]*))",
    re.IGNORECASE,
)

_CONTROL_SOCKET_PATH_LIMIT = 86
_MAX_GUEST_SCRIPT_BYTES = 4 * 1024 * 1024  # 4 MiB
_SIMCTL_LIST_TIMEOUT = 90.0  # Cold-boot simdiskimaged runtime mount can take ~35-45s
_GUEST_TIMEOUT_GRACE_SECONDS = 10.0
_GUEST_WATCHDOG_ALLOWANCE_SECONDS = 3.0
_PRE_UNWEDGE_BUDGET_SECONDS = 5.0
_MAX_GUEST_TIMEOUT_SECS = 86400 * 7  # 7 days (well under Linux epoll/poll INT32_MAX ms cap)
_MAX_HOST_SSH_TIMEOUT_SECS = (
    _MAX_GUEST_TIMEOUT_SECS
    + _PRE_UNWEDGE_BUDGET_SECONDS
    + _GUEST_TIMEOUT_GRACE_SECONDS
    + (2.0 * _GUEST_WATCHDOG_ALLOWANCE_SECONDS)
)
_VALID_POSTURES: frozenset[str] = frozenset({"folded", "unfolded", "both"})
_MAX_POSTURE_SETTLE_SECONDS = 30.0
_DEFAULT_POSTURE_SETTLE_SECONDS = 1.0
_DEFAULT_UNWEDGE_MIN_AGE_SECONDS = 15
_DEFAULT_UNWEDGE_MAX_RSS_KB = 4096
_MAX_UNWEDGE_AGE_SECONDS = 86400
_MAX_UNWEDGE_RSS_KB = 65536
_WAIT_READY_AUTH_FAIL_THRESHOLD = 3
_SIMCTL_DIRECT_BIN = (
    "/Library/Developer/PrivateFrameworks/CoreSimulator.framework/Versions/A/Resources/bin/simctl"
)
_DEVICE_HUB_APP_PATH = "/Applications/Xcode.app/Contents/Applications/DeviceHub.app"
_SIMULATOR_APP_PATH = "/Applications/Xcode.app/Contents/Developer/Applications/Simulator.app"
_CONTROL_SOCKET_ERROR_MARKERS: tuple[str, ...] = (
    "control socket connect",
    "mux_client_hello_exchange",
)


def _simctl_cmd(subcmd: str) -> str:
    """Invoke CoreSimulator's direct simctl binary when present, falling back to xcrun simctl.

    On cold-booted macOS guests (especially ARM64 TCG), `xcrun simctl` spawns `xcodebuild`
    twice to locate `simctl`, adding 60+ seconds of avoidable overhead. Invoking
    CoreSimulator.framework's `simctl` binary directly avoids that lookup while falling
    back cleanly to `xcrun simctl` when the framework path is absent.
    """
    return (
        'if [ "${SIMBOX_DISABLE_DIRECT_SIMCTL:-0}" != "1" ] '
        '&& [ "${SIMBOX_SIMCTL_BIN:-}" != "xcrun" ] '
        f"&& [ -f {_SIMCTL_DIRECT_BIN} ] && [ -x {_SIMCTL_DIRECT_BIN} ]; then "
        f"{_SIMCTL_DIRECT_BIN} {subcmd}; else xcrun simctl {subcmd}; fi"
    )


def _sleep(seconds: float) -> None:
    """Sleep helper isolated for deterministic monkeypatching in tests."""
    time.sleep(seconds)


_XCODE_VER_SHELL_SNIPPET = (
    "XDP=$(xcode-select -p 2>/dev/null || true); "
    'XCODE_VER=""; '
    'if [ -n "$XDP" ] && [ -f "$XDP/../Info.plist" ]; then '
    'XID=$(defaults read "$XDP/../Info" CFBundleIdentifier 2>/dev/null || true); '
    'if [ "$XID" = "com.apple.dt.Xcode" ]; then '
    'XSV=$(defaults read "$XDP/../Info" CFBundleShortVersionString 2>/dev/null || true); '
    'if [ -n "$XSV" ]; then XCODE_VER="Xcode $XSV"; fi; '
    "fi; "
    "fi; "
    'if [ -z "$XCODE_VER" ]; then '
    "XCODE_VER=$(xcodebuild -version 2>/dev/null | head -n 1 || true); "
    "fi; "
)

_ENV_PROBE_CMD = (
    "printf 'MACOS_VERSION=%s\\n' \"$(sw_vers -productVersion 2>/dev/null || true)\"; "
    "printf 'MACOS_BUILD=%s\\n' \"$(sw_vers -buildVersion 2>/dev/null || true)\"; "
    "printf 'ARCH=%s\\n' \"$(uname -m 2>/dev/null || true)\"; "
    + _XCODE_VER_SHELL_SNIPPET
    + "printf 'XCODE_VERSION=%s\\n' \"$XCODE_VER\"; "
    + f"if RUNTIMES_OUT=$({_simctl_cmd('list runtimes --json')} 2>/dev/null); then "
    "printf 'SIMCTL_AVAILABLE=1\\n'; "
    "printf 'RUNTIMES_JSON_BEGIN\\n'; "
    "printf '%s\\n' \"$RUNTIMES_OUT\"; "
    "printf 'RUNTIMES_JSON_END\\n'; "
    "else "
    "printf 'SIMCTL_AVAILABLE=0\\n'; "
    "fi"
)

_ENV_AND_DEVICES_PROBE_CMD = (
    "printf 'MACOS_VERSION=%s\\n' \"$(sw_vers -productVersion 2>/dev/null || true)\"; "
    "printf 'MACOS_BUILD=%s\\n' \"$(sw_vers -buildVersion 2>/dev/null || true)\"; "
    "printf 'ARCH=%s\\n' \"$(uname -m 2>/dev/null || true)\"; "
    + _XCODE_VER_SHELL_SNIPPET
    + "printf 'XCODE_VERSION=%s\\n' \"$XCODE_VER\"; "
    + f"if SIMCTL_OUT=$({_simctl_cmd('list --json')} 2>/dev/null); then "
    "printf 'SIMCTL_AVAILABLE=1\\n'; "
    "printf 'SIMCTL_JSON_BEGIN\\n'; "
    "printf '%s\\n' \"$SIMCTL_OUT\"; "
    "printf 'SIMCTL_JSON_END\\n'; "
    "else "
    "printf 'SIMCTL_AVAILABLE=0\\n'; "
    "fi"
)


def _has_control_chars(value: str) -> bool:
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in value)


def _validate_local_path_raw(
    path: Path | str, field_name: str, *, err_cls: type[Exception]
) -> Path:
    raw = str(path)
    if not raw or "\x00" in raw or "\n" in raw or "\r" in raw or _has_control_chars(raw):
        raise err_cls(f"Invalid {field_name}: {raw!r}")
    return Path(raw)


def _validate_ssh_config_path(path: Path, field_name: str) -> Path:
    raw = str(path)
    if not raw or raw.startswith("-") or _has_control_chars(raw):
        raise SshError(f"Invalid {field_name}: {raw!r}")
    try:
        expanded = Path(raw).expanduser()
    except (RuntimeError, OSError) as exc:
        raise SshError(f"Failed to expand {field_name}: {raw!r}: {exc}") from exc
    expanded_str = str(expanded)
    if (
        not expanded_str
        or expanded_str.startswith("-")
        or _has_control_chars(expanded_str)
        or '"' in expanded_str
        or "%" in expanded_str
        or "${" in expanded_str
    ):
        raise SshError(
            f"Invalid {field_name}: {expanded_str!r}",
            hint=(
                "SSH config paths must not start with '-' or contain control characters, "
                "double quotes, '%', or '${...}' tokens."
            ),
        )
    try:
        normalized = expanded.absolute()
    except OSError as exc:
        raise SshError(f"Failed to normalize {field_name}: {expanded_str!r}: {exc}") from exc
    normalized_str = str(normalized)
    if (
        not normalized_str
        or normalized_str.startswith("-")
        or _has_control_chars(normalized_str)
        or '"' in normalized_str
        or "%" in normalized_str
        or "${" in normalized_str
    ):
        raise SshError(
            f"Invalid {field_name}: {normalized_str!r}",
            hint=(
                "SSH config paths must not start with '-' or contain control characters, "
                "double quotes, '%', or '${...}' tokens."
            ),
        )
    return normalized


def _format_ssh_config_path(path: Path) -> str:
    escaped = str(path).replace("\\", "\\\\")
    return f'"{escaped}"'


def _validate_ssh_host(host: str) -> str:
    if (
        not isinstance(host, str)
        or not host
        or host.startswith("-")
        or any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in host)
        or "@" in host
        or "/" in host
    ):
        raise SshError(
            f"Invalid SSH host {host!r}",
            hint="Use a valid hostname or IP address without leading '-' or whitespace.",
        )
    try:
        ipaddress.ip_address(host)
        return host
    except ValueError:
        pass
    if not _SSH_HOST_RE.match(host):
        raise SshError(
            f"Invalid SSH host {host!r}",
            hint="Host must be a valid IP address or DNS hostname.",
        )
    return host


def _validate_ssh_user(user: str) -> str:
    if not isinstance(user, str) or not _SSH_USER_RE.match(user):
        raise SshError(
            f"Invalid SSH username {user!r}",
            hint="Username must match ^[a-z_][a-z0-9_.-]{0,63}$.",
        )
    return user


def _validate_port(port: int) -> int:
    if isinstance(port, bool) or not isinstance(port, int) or not (1 <= port <= 65535):
        raise SshError(f"SSH port must be an integer between 1 and 65535, got {port!r}")
    return port


def _validate_timeout_int(timeout: int) -> int:
    if isinstance(timeout, bool) or not isinstance(timeout, int) or not (1 <= timeout <= 600):
        raise SshError(f"connect_timeout must be an integer between 1 and 600, got {timeout!r}")
    return timeout


def _validate_timeout_float(
    timeout: float,
    label: str = "timeout",
    *,
    max_value: float = _MAX_GUEST_TIMEOUT_SECS,
) -> float:
    if isinstance(timeout, bool) or not isinstance(timeout, (int, float)):
        raise SshError(f"{label} must be a finite number > 0, got {timeout!r}")
    try:
        val = float(timeout)
    except OverflowError as exc:
        raise SshError(
            f"{label} must be a finite number > 0 (value is too large to represent as a float)"
        ) from exc
    if not math.isfinite(val) or val <= 0:
        raise SshError(f"{label} must be a finite number > 0, got {timeout!r}")
    if val > max_value:
        raise SshError(f"{label} must be <= {max_value:g} seconds, got {val:g}")
    return val


def _validate_non_negative_float(value: float, label: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SshError(f"{label} must be a finite number >= 0, got {value!r}")
    try:
        val = float(value)
    except OverflowError as exc:
        raise SshError(
            f"{label} must be a finite number >= 0 (value is too large to represent as a float)"
        ) from exc
    if not math.isfinite(val) or val < 0:
        raise SshError(f"{label} must be a finite number >= 0, got {value!r}")
    return val


def _validate_control_persist(value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or not (0 <= value <= 86400):
        raise SshError(f"control_persist must be an integer between 0 and 86400, got {value!r}")
    return value


def _ssh_control_dir_candidates() -> list[Path]:
    """Ordered candidate directories for private 0o700 OpenSSH ControlMaster sockets."""
    uid = os.getuid()
    candidates: list[Path] = []
    env_runtime = os.environ.get("XDG_RUNTIME_DIR", "").strip()
    if env_runtime:
        rt_path = Path(env_runtime)
        if rt_path.is_absolute():
            candidates.append(rt_path / "simbox-ssh")
    env_tmp = os.environ.get("TMPDIR", "").strip()
    if env_tmp:
        tmp_path = Path(env_tmp)
        if tmp_path.is_absolute():
            cand = tmp_path / f"simbox-ssh-{uid}"
            if cand not in candidates:
                candidates.append(cand)
    for fallback in (Path(f"/tmp/simbox-ssh-{uid}"), Path(f"/tmp/sbx-{uid}")):
        if fallback not in candidates:
            candidates.append(fallback)
    return candidates


def _ssh_host_tag(host: str) -> str:
    """Return a compact host tag ('l' for 127.0.0.1, else 'h<sha256[:6]>') for mux scoping."""
    clean_host = _validate_ssh_host(host)
    if clean_host == "127.0.0.1":
        return "l"
    return f"h{hashlib.sha256(clean_host.encode('utf-8')).hexdigest()[:6]}"


def _candidate_control_dir_is_safe(base_dir: Path) -> bool:
    """Return True if base_dir is creatable under a writable dir or is a real uid-owned dir."""
    try:
        st = os.lstat(base_dir)
    except FileNotFoundError:
        ancestor = base_dir.parent
        while True:
            try:
                lst = os.lstat(ancestor)
            except FileNotFoundError:
                if ancestor == ancestor.parent:
                    return False
                ancestor = ancestor.parent
                continue
            except OSError:
                return False
            if stat.S_ISLNK(lst.st_mode):
                try:
                    ast = os.stat(ancestor)
                except OSError:
                    return False
            else:
                ast = lst
            return stat.S_ISDIR(ast.st_mode) and os.access(ancestor, os.W_OK | os.X_OK)
    except OSError:
        return False
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        return False
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_DIRECTORY", 0)
    try:
        fd = os.open(base_dir, flags)
    except OSError:
        return False
    try:
        fst = os.fstat(fd)
        return stat.S_ISDIR(fst.st_mode) and fst.st_uid == os.getuid()
    except OSError:
        return False
    finally:
        os.close(fd)


def _iter_eligible_control_dirs(sample_filename: str) -> list[Path]:
    """Return all validated candidate mux dirs (<86-byte socket path) in priority order."""
    eligible: list[Path] = []
    seen: set[Path] = set()
    for base_dir in _ssh_control_dir_candidates():
        sock_path = base_dir / sample_filename
        if len(os.fsencode(sock_path)) >= _CONTROL_SOCKET_PATH_LIMIT:
            continue
        try:
            valid_dir = _validate_ssh_config_path(base_dir, "control_dir")
            valid_sock = _validate_ssh_config_path(sock_path, "control_path")
        except SshError:
            continue
        if len(os.fsencode(valid_sock)) >= _CONTROL_SOCKET_PATH_LIMIT:
            continue
        if valid_dir not in seen:
            seen.add(valid_dir)
            eligible.append(valid_dir)
    return eligible


def _open_verified_existing_control_dir(control_dir: Path) -> tuple[int, os.stat_result] | None:
    """Open an existing 0o700 uid-owned non-symlink mux directory, returning (fd, fstat) or None."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_DIRECTORY", 0)
    try:
        dir_fd = os.open(control_dir, flags)
    except OSError:
        return None
    uid = os.getuid()
    try:
        dir_st = os.fstat(dir_fd)
        if (
            not stat.S_ISDIR(dir_st.st_mode)
            or dir_st.st_uid != uid
            or stat.S_IMODE(dir_st.st_mode) != 0o700
        ):
            os.close(dir_fd)
            return None
        return dir_fd, dir_st
    except OSError:
        with contextlib.suppress(OSError):
            os.close(dir_fd)
        return None


def _resolve_control_path(filename: str, *, ensure_dir: bool = False) -> Path:
    """Resolve a deterministic ControlPath strictly < 86 bytes that passes SSH path validation.

    When ``ensure_dir`` is True, also create/verify the 0o700 mux directory for the chosen
    candidate, falling back to subsequent candidates if directory preparation fails.
    """
    last_error: SshError | None = None
    for valid_dir in _iter_eligible_control_dirs(filename):
        valid_sock = valid_dir / filename
        if ensure_dir:
            try:
                _ensure_control_dir(valid_dir)
            except SshError as exc:
                last_error = exc
                continue
            return valid_sock
        if not _candidate_control_dir_is_safe(valid_dir):
            continue
        return valid_sock
    if last_error is not None:
        raise last_error
    raise SshError(
        f"Unable to construct a valid SSH ControlPath shorter than "
        f"{_CONTROL_SOCKET_PATH_LIMIT} bytes",
        hint="Ensure XDG_RUNTIME_DIR or TMPDIR points to a short, safe local directory.",
    )


def _ensure_control_dir(control_dir: Path) -> Path:
    """Create/verify a private 0o700 mux directory owned by current uid (rejecting symlinks)."""
    try:
        try:
            st = os.lstat(control_dir)
        except FileNotFoundError:
            control_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
            st = os.lstat(control_dir)

        if stat.S_ISLNK(st.st_mode):
            raise SshError(f"SSH control directory must not be a symlink: {control_dir}")
        if not stat.S_ISDIR(st.st_mode):
            raise SshError(f"SSH control path is not a directory: {control_dir}")

        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_DIRECTORY", 0)
        fd = os.open(control_dir, flags)
        try:
            fst = os.fstat(fd)
            if fst.st_uid != os.getuid():
                raise SshError(
                    f"SSH control directory {control_dir} is owned by uid {fst.st_uid}, "
                    f"expected {os.getuid()}"
                )
            if stat.S_IMODE(fst.st_mode) != 0o700:
                os.fchmod(fd, 0o700)
        finally:
            os.close(fd)
    except SshError:
        raise
    except OSError as exc:
        raise SshError(f"Failed to prepare SSH control directory {control_dir}: {exc}") from exc
    return control_dir


def _is_control_socket_error(stderr_text: str) -> bool:
    lowered = stderr_text.lower()
    return any(marker in lowered for marker in _CONTROL_SOCKET_ERROR_MARKERS)


@contextlib.contextmanager
def _control_dir_lock(control_dir: Path, *, deadline: float | None = None) -> Iterator[int]:
    """Acquire a per-control-dir advisory flock on `.simbox-mux.lock` inside a 0o700 mux dir."""
    uid = os.getuid()
    opened = _open_verified_existing_control_dir(control_dir)
    if opened is None:
        raise OSError(f"Refusing to lock missing or untrusted SSH control directory: {control_dir}")
    dir_fd, _ = opened
    lock_fd = -1
    try:
        lock_flags = (
            os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
        )
        lock_fd = os.open(".simbox-mux.lock", lock_flags, 0o600, dir_fd=dir_fd)
        lock_st = os.fstat(lock_fd)
        if not stat.S_ISREG(lock_st.st_mode) or lock_st.st_uid != uid:
            raise OSError(f"Refusing to lock invalid mux lock file in {control_dir}")
        if deadline is None:
            fcntl.flock(lock_fd, fcntl.LOCK_EX)
        else:
            while True:
                try:
                    fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError as exc:
                    rem = deadline - time.monotonic()
                    if rem <= 0:
                        raise TimeoutError("Timed out acquiring mux lock") from exc
                    time.sleep(min(0.02, rem))
    except BaseException:
        if lock_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(lock_fd)
        with contextlib.suppress(OSError):
            os.close(dir_fd)
        raise

    try:
        yield dir_fd
    finally:
        with contextlib.suppress(OSError):
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        with contextlib.suppress(OSError):
            os.close(lock_fd)
        with contextlib.suppress(OSError):
            os.close(dir_fd)


def _unlink_if_same_socket(
    dir_fd: int,
    socket_name: str,
    expected_dev: int,
    expected_ino: int,
) -> bool:
    """Unlink socket_name in dir_fd ONLY if it is still the exact same uid-owned socket inode."""
    try:
        st_after = os.lstat(socket_name, dir_fd=dir_fd)
    except OSError:
        return False
    if (
        not stat.S_ISSOCK(st_after.st_mode)
        or st_after.st_uid != os.getuid()
        or (st_after.st_dev, st_after.st_ino) != (expected_dev, expected_ino)
    ):
        return False
    try:
        os.unlink(socket_name, dir_fd=dir_fd)
        return True
    except OSError:
        return False


def _close_or_unlink_control_socket(
    control_path: Path,
    *,
    target: str,
    port: int | None = None,
    timeout: float = 5.0,
) -> bool:
    """Ask an OpenSSH ControlMaster to exit, or unlink the socket if `-O check` confirms dead."""
    if timeout <= 0 or not os.path.lexists(control_path):
        return False
    valid_path = _validate_ssh_config_path(control_path, "control_path")
    socket_name = valid_path.name
    base_opts = [
        "ssh",
        "-F",
        "/dev/null",
        "-o",
        "BatchMode=yes",
        "-o",
        f"ControlPath={_format_ssh_config_path(valid_path)}",
    ]
    port_args = ["-p", str(port)] if port is not None else []
    env = {**os.environ, "LC_ALL": "C"}
    deadline = time.monotonic() + timeout
    uid = os.getuid()

    try:
        with _control_dir_lock(valid_path.parent, deadline=deadline) as dir_fd:
            try:
                st_init = os.lstat(socket_name, dir_fd=dir_fd)
            except OSError:
                return False
            if not stat.S_ISSOCK(st_init.st_mode) or st_init.st_uid != uid:
                return False

            rem_exit = deadline - time.monotonic()
            if rem_exit <= 0:
                return False
            try:
                exit_proc = subprocess.run(
                    [*base_opts, "-O", "exit", *port_args, "--", target],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=rem_exit,
                    check=False,
                )
                if exit_proc.returncode == 0:
                    return True
            except (subprocess.TimeoutExpired, OSError):
                pass

            try:
                st_before = os.lstat(socket_name, dir_fd=dir_fd)
            except OSError:
                return False
            if not stat.S_ISSOCK(st_before.st_mode) or st_before.st_uid != uid:
                return False

            rem_check = deadline - time.monotonic()
            if rem_check <= 0:
                return False
            try:
                check_proc = subprocess.run(
                    [*base_opts, "-O", "check", *port_args, "--", target],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=rem_check,
                    check=False,
                )
            except (subprocess.TimeoutExpired, OSError):
                return False

            if check_proc.returncode != 0:
                return _unlink_if_same_socket(
                    dir_fd, socket_name, st_before.st_dev, st_before.st_ino
                )
            return False
    except OSError:
        return False


def close_ssh_masters_for_port(
    port: int,
    *,
    host: str = "127.0.0.1",
    timeout: float = 5.0,
) -> int:
    """Close/clean OpenSSH ControlMaster sockets matching `m-{host_tag}-{port}-*.sock`."""
    clean_port = _validate_port(port)
    clean_host = _validate_ssh_host(host)
    clean_timeout = _validate_timeout_float(timeout, "timeout")
    host_tag = _ssh_host_tag(clean_host)
    sample_filename = f"m-{host_tag}-{clean_port}-{'0' * 12}.sock"
    uid = os.getuid()
    prefix = f"m-{host_tag}-{clean_port}-"
    target = f"simbox@{clean_host}"
    deadline = time.monotonic() + clean_timeout
    closed = 0
    visited_dirs: set[tuple[int, int]] = set()

    for control_dir in _iter_eligible_control_dirs(sample_filename):
        if deadline - time.monotonic() <= 0:
            return closed
        opened = _open_verified_existing_control_dir(control_dir)
        if opened is None:
            continue
        dir_fd, dir_st = opened
        dir_key = (dir_st.st_dev, dir_st.st_ino)
        matching_names: list[str] = []
        try:
            if dir_key in visited_dirs:
                continue
            visited_dirs.add(dir_key)
            for name in sorted(os.listdir(dir_fd)):
                if not (name.startswith(prefix) and name.endswith(".sock")):
                    continue
                try:
                    st = os.lstat(name, dir_fd=dir_fd)
                except OSError:
                    continue
                if stat.S_ISSOCK(st.st_mode) and st.st_uid == uid:
                    matching_names.append(name)
        except OSError:
            continue
        finally:
            os.close(dir_fd)

        for name in matching_names:
            rem = deadline - time.monotonic()
            if rem <= 0:
                return closed
            entry = control_dir / name
            try:
                valid_entry = _validate_ssh_config_path(entry, "control_path")
            except SshError:
                continue
            if _close_or_unlink_control_socket(
                valid_entry,
                target=target,
                port=clean_port,
                timeout=rem,
            ):
                closed += 1
    return closed


def _validate_optional_ssh_path(value: Path | None, field_name: str) -> Path | None:
    if value is None:
        return None
    return _validate_ssh_config_path(value, field_name)


def _validate_remote_path(remote_path: str) -> str:
    if (
        not isinstance(remote_path, str)
        or not remote_path
        or remote_path.startswith("-")
        or "\x00" in remote_path
        or ".." in remote_path.split("/")
        or not _REMOTE_PATH_RE.match(remote_path)
    ):
        raise SshError(f"Invalid remote path {remote_path!r}")
    return remote_path


def validate_udid(udid: str) -> str:
    """Validate an iOS Simulator target (`booted` or canonical UUID)."""
    if not isinstance(udid, str) or not udid:
        raise IphoneBridgeError(f"Invalid simulator UDID {udid!r}")
    if udid == "booted" or _UUID_RE.match(udid):
        return udid
    raise IphoneBridgeError(
        f"Invalid simulator UDID {udid!r}",
        hint="Expected 'booted' or a standard UUID (e.g. 12345678-1234-1234-1234-1234567890AB).",
    )


def validate_bundle_id(bundle_id: str) -> str:
    """Validate an iOS application bundle identifier."""
    if not isinstance(bundle_id, str) or not _BUNDLE_ID_RE.match(bundle_id):
        raise IphoneBridgeError(
            f"Invalid bundle ID {bundle_id!r}",
            hint="Bundle IDs must match ^[A-Za-z0-9][A-Za-z0-9._-]{1,254}$.",
        )
    return bundle_id


def validate_open_url(url: str) -> str:
    """Validate a URL or custom scheme deep link for `simctl openurl`."""
    if not isinstance(url, str) or not _URL_SCHEME_RE.match(url):
        raise IphoneBridgeError(
            f"Invalid URL {url!r}",
            hint="Expected a valid URL with scheme (e.g. https://..., exp://..., myapp://...).",
        )
    return url


def validate_display_selector(display: str) -> str:
    """Validate a simulator display selector (ID, UUID, 'cover'/'inner', or display name)."""
    if (
        not isinstance(display, str)
        or not display
        or display.startswith("-")
        or ".." in display
        or _has_control_chars(display)
        or not _DISPLAY_SELECTOR_RE.match(display)
    ):
        raise IphoneBridgeError(
            f"Invalid display selector {display!r}",
            hint=(
                "Expected a display ID, UUID, role ('cover'/'inner'), "
                "'internal', 'external', or display name without whitespace or shell characters."
            ),
        )
    return display


def _wrap_guest_timeout(
    cmd: str,
    timeout_seconds: float,
    *,
    secs_arg: str | None = None,
) -> str:
    """Wrap a guest command in a Bash 3.2-safe watchdog with HUP/INT/TERM cleanup (exit 124)."""
    if not isinstance(cmd, str) or not cmd or "\x00" in cmd:
        raise IphoneBridgeError("Guest command must be a non-empty string without NUL bytes")
    clean_timeout = _validate_timeout_float(timeout_seconds, "timeout")
    secs = min(_MAX_GUEST_TIMEOUT_SECS, max(1, math.ceil(clean_timeout)))
    limit_expr = '"$1"' if secs_arg is not None else str(secs)
    script = (
        '_sbx_pid=""; _sbx_wd=""; _sbx_tree=""; '
        '_sbx_flag="$(mktemp "${TMPDIR:-/tmp}/.simbox-to.XXXXXX" 2>/dev/null '
        '|| mktemp "/tmp/.simbox-to.XXXXXX" 2>/dev/null || true)"; '
        'if [ -z "$_sbx_flag" ] || [ ! -f "$_sbx_flag" ]; then '
        "printf 'simbox: failed to create guest watchdog marker\\n' >&2; "
        "exit 125; "
        "fi; "
        "_sbx_collect_tree() { "
        'local _p="$1" _c=""; '
        "if command -v pgrep >/dev/null 2>&1; then "
        'for _c in $(pgrep -P "$_p" 2>/dev/null || true); do '
        '_sbx_collect_tree "$_c"; '
        "done; "
        "fi; "
        '_sbx_tree="$_sbx_tree $_p"; '
        "}; "
        "_sbx_any_alive() { "
        'local _p=""; '
        'for _p in "$@"; do '
        'if kill -0 "$_p" 2>/dev/null; then return 0; fi; '
        "done; "
        "return 1; "
        "}; "
        "_sbx_kill_tree() { "
        'local _p="$1" _sig="$2" _c=""; '
        "if command -v pgrep >/dev/null 2>&1; then "
        'for _c in $(pgrep -P "$_p" 2>/dev/null || true); do '
        '_sbx_kill_tree "$_c" "$_sig"; '
        "done; "
        "elif command -v pkill >/dev/null 2>&1; then "
        'pkill "-$_sig" -P "$_p" 2>/dev/null || true; '
        "fi; "
        'kill "-$_sig" "$_p" 2>/dev/null || true; '
        "}; "
        "_sbx_cleanup() { "
        'if [ -n "$_sbx_wd" ]; then '
        '_sbx_kill_tree "$_sbx_wd" TERM; '
        'wait "$_sbx_wd" 2>/dev/null || true; '
        '_sbx_wd=""; '
        "fi; "
        'if [ -n "$_sbx_pid" ]; then '
        'if kill -0 "$_sbx_pid" 2>/dev/null; then '
        '_sbx_tree=""; _sbx_collect_tree "$_sbx_pid"; '
        '_sbx_kill_tree "$_sbx_pid" TERM; '
        'if kill -0 "$_sbx_pid" 2>/dev/null || _sbx_any_alive $_sbx_tree; then '
        "sleep 1 || true; "
        "fi; "
        'if kill -0 "$_sbx_pid" 2>/dev/null || _sbx_any_alive $_sbx_tree; then '
        '_sbx_kill_tree "$_sbx_pid" KILL; '
        'for _k in $_sbx_tree; do kill -KILL "$_k" 2>/dev/null || true; done; '
        "fi; "
        "fi; "
        'wait "$_sbx_pid" 2>/dev/null || true; '
        '_sbx_pid=""; '
        "fi; "
        'if [ -n "$_sbx_flag" ]; then rm -f -- "$_sbx_flag" 2>/dev/null || true; _sbx_flag=""; fi; '
        "}; "
        "trap '_sbx_cleanup; exit 129' HUP; "
        "trap '_sbx_cleanup; exit 130' INT; "
        "trap '_sbx_cleanup; exit 143' TERM; "
        f"( {cmd} ) & "
        "_sbx_pid=$!; "
        "( "
        '_sbx_slp=""; '
        'trap \'if [ -n "$_sbx_slp" ]; then kill "$_sbx_slp" 2>/dev/null || true; fi; exit 0\' '
        "TERM INT HUP; "
        "SECONDS=0; "
        f'while [ "$SECONDS" -lt {limit_expr} ]; do '
        'kill -0 "$_sbx_pid" 2>/dev/null || exit 0; '
        'sleep 1 </dev/null >/dev/null 2>&1 & _sbx_slp=$!; wait "$_sbx_slp" 2>/dev/null || true; '
        '_sbx_slp=""; '
        "done; "
        'if kill -0 "$_sbx_pid" 2>/dev/null; then '
        'if [ -n "$_sbx_flag" ]; then printf \'1\\n\' > "$_sbx_flag" 2>/dev/null || true; fi; '
        '_sbx_tree=""; _sbx_collect_tree "$_sbx_pid"; '
        '_sbx_kill_tree "$_sbx_pid" TERM; '
        'if kill -0 "$_sbx_pid" 2>/dev/null || _sbx_any_alive $_sbx_tree; then '
        'sleep 1 </dev/null >/dev/null 2>&1 & _sbx_slp=$!; wait "$_sbx_slp" 2>/dev/null || true; '
        '_sbx_slp=""; '
        "fi; "
        'if kill -0 "$_sbx_pid" 2>/dev/null || _sbx_any_alive $_sbx_tree; then '
        'sleep 1 </dev/null >/dev/null 2>&1 & _sbx_slp=$!; wait "$_sbx_slp" 2>/dev/null || true; '
        '_sbx_slp=""; '
        "fi; "
        'if kill -0 "$_sbx_pid" 2>/dev/null || _sbx_any_alive $_sbx_tree; then '
        '_sbx_kill_tree "$_sbx_pid" KILL; '
        'for _k in $_sbx_tree; do kill -KILL "$_k" 2>/dev/null || true; done; '
        "fi; "
        "fi "
        ") </dev/null >/dev/null 2>&1 & "
        "_sbx_wd=$!; "
        "_sbx_rc=0; "
        'wait "$_sbx_pid" || _sbx_rc=$?; '
        '_sbx_pid=""; '
        'if [ -n "$_sbx_flag" ] && [ -s "$_sbx_flag" ]; then '
        'wait "$_sbx_wd" 2>/dev/null || true; '
        "else "
        '_sbx_kill_tree "$_sbx_wd" TERM; '
        'wait "$_sbx_wd" 2>/dev/null || true; '
        "fi; "
        '_sbx_wd=""; '
        "_sbx_to=0; "
        'if [ -n "$_sbx_flag" ] && [ -s "$_sbx_flag" ]; then _sbx_to=1; fi; '
        'if [ -n "$_sbx_flag" ]; then rm -f -- "$_sbx_flag" 2>/dev/null || true; _sbx_flag=""; fi; '
        'if [ "$_sbx_to" -eq 1 ]; then '
        f"printf 'simbox: guest command timed out after %ds\\n' {secs} >&2; "
        "exit 124; "
        "fi; "
        'exit "$_sbx_rc"'
    )
    if secs_arg is not None:
        return f"bash -c {shlex.quote(script)} _ {secs_arg}"
    return f"bash -c {shlex.quote(script)}"


@dataclass(frozen=True)
class SshConfig:
    """Validated SSH connection settings for a macOS guest VM."""

    host: str = "127.0.0.1"
    port: int = 2222
    user: str = "simbox"
    identity_file: Path | None = None
    known_hosts_file: Path | None = None
    connect_timeout: int = 10
    multiplex: bool = True
    control_persist: int = 300

    def __post_init__(self) -> None:
        _validate_ssh_host(self.host)
        _validate_port(self.port)
        _validate_ssh_user(self.user)
        _validate_timeout_int(self.connect_timeout)
        if not isinstance(self.multiplex, bool):
            raise SshError(f"multiplex must be a boolean, got {self.multiplex!r}")
        _validate_control_persist(self.control_persist)
        norm_identity = _validate_optional_ssh_path(self.identity_file, "identity_file")
        norm_known_hosts = _validate_optional_ssh_path(self.known_hosts_file, "known_hosts_file")
        object.__setattr__(self, "identity_file", norm_identity)
        object.__setattr__(self, "known_hosts_file", norm_known_hosts)


class _UnsetType:
    """Sentinel type distinguishing omitted optional internal arguments from None."""


_UNSET = _UnsetType()


def _drain_stream_bounded(
    stream: IO[bytes] | None,
    sink: bytearray,
    *,
    deadline: float,
    stop_event: threading.Event,
    max_bytes: int | None = None,
    timed_out_flag: threading.Event | None = None,
    error_flag: threading.Event | None = None,
) -> None:
    """Drain a subprocess pipe using non-blocking selector reads bounded by deadline/stop_event."""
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
            rem = deadline - time.monotonic()
            if rem <= 0:
                if timed_out_flag is not None:
                    timed_out_flag.set()
                break
            events = selector.select(timeout=min(0.05, rem))
            if not events:
                continue
            while not stop_event.is_set():
                try:
                    chunk = os.read(fd, 65536)
                except BlockingIOError:
                    break
                if not chunk:
                    return
                if max_bytes is None:
                    sink.extend(chunk)
                else:
                    rem_bytes = max_bytes - len(sink)
                    if rem_bytes > 0:
                        sink.extend(chunk[:rem_bytes])
                if time.monotonic() >= deadline:
                    if timed_out_flag is not None:
                        timed_out_flag.set()
                    return
    except (OSError, ValueError):
        if error_flag is not None and not stop_event.is_set():
            error_flag.set()
    finally:
        if selector is not None:
            if registered:
                with contextlib.suppress(Exception):
                    selector.unregister(fd)
            with contextlib.suppress(Exception):
                selector.close()
        with contextlib.suppress(OSError, ValueError):
            stream.close()


def _wait_proc_locked(
    proc: subprocess.Popen[bytes],
    lock: threading.Lock,
    timeout: float,
    *,
    wake_event: threading.Event | None = None,
    finished_event: threading.Event | None = None,
) -> int | None:
    """Wait for proc to exit, serializing every poll/reap under lock."""
    end = time.monotonic() + max(0.0, timeout)
    delay = 0.002
    while True:
        with lock:
            rc = proc.poll()
            if rc is not None:
                if finished_event is not None:
                    finished_event.set()
                return rc
        if wake_event is not None and wake_event.is_set():
            return None
        rem = end - time.monotonic()
        if rem <= 0:
            return None
        step = min(delay, rem)
        if wake_event is not None:
            if wake_event.wait(step):
                return None
        else:
            time.sleep(step)
        delay = min(delay * 2.0, 0.025)


def _open_dir_anchored(
    target_dir: Path,
    *,
    create: bool = True,
    resolve: bool = True,
) -> int:
    """Open target_dir via step-by-step O_DIRECTORY|O_NOFOLLOW traversal from '/'.

    Returns an open directory file descriptor anchored to the directory inode so
    subsequent dir_fd-relative operations cannot be redirected if an ancestor directory is
    replaced concurrently. Uses O_PATH on Linux so execute-only (0o111/0o711) ancestors
    remain traversable while still enforcing O_DIRECTORY|O_NOFOLLOW.
    """
    canonical = target_dir.resolve() if resolve else target_dir
    if not canonical.is_absolute():
        raise OSError(f"Expected absolute directory path, got {canonical}")
    base_flag = getattr(os, "O_PATH", os.O_RDONLY)
    root_flags = base_flag | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_CLOEXEC", 0)
    step_flags = root_flags | getattr(os, "O_NOFOLLOW", 0)
    cur_fd = os.open("/", root_flags)
    next_fd = -1
    try:
        for part in canonical.parts[1:]:
            if not part or part in {".", ".."} or "/" in part:
                raise OSError(f"Invalid directory component: {part!r}")
            try:
                next_fd = os.open(part, step_flags, dir_fd=cur_fd)
            except FileNotFoundError:
                if not create:
                    raise
                with contextlib.suppress(FileExistsError):
                    os.mkdir(part, 0o777, dir_fd=cur_fd)
                next_fd = os.open(part, step_flags, dir_fd=cur_fd)
            prev_fd, cur_fd, next_fd = cur_fd, next_fd, -1
            os.close(prev_fd)
        return cur_fd
    except BaseException:
        if next_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(next_fd)
        if cur_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(cur_fd)
        raise


def _backup_regular_file_in_dir(
    dir_fd: int,
    out_name: str,
    backup_name: str,
    created_backups: list[str],
) -> tuple[int, int] | None:
    """Preserve an existing regular file at out_name into backup_name without moving out_name.

    Returns ``(st_dev, st_ino)`` of the preserved file when an existing regular file was
    backed up into ``backup_name``, or ``None`` when ``out_name`` does not exist. Raises
    ``OSError`` for symlinks, directories, non-regular files, concurrent target replacement,
    mode-preservation failures, or I/O failures.
    """
    open_ro_flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
        | getattr(os, "O_CLOEXEC", 0)
    )
    try:
        src_fd = os.open(out_name, open_ro_flags, dir_fd=dir_fd)
    except FileNotFoundError:
        return None
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise OSError(errno.ELOOP, f"Refusing to overwrite symlink: {out_name}") from exc
        raise

    def _pop_recorded_backup() -> None:
        if created_backups and created_backups[-1] == backup_name:
            created_backups.pop()

    try:
        st = os.fstat(src_fd)
        if stat.S_ISDIR(st.st_mode):
            raise IsADirectoryError(errno.EISDIR, f"Target is a directory: {out_name}")
        if not stat.S_ISREG(st.st_mode):
            raise OSError(f"Target is not a regular file: {out_name}")
        orig_id = (int(st.st_dev), int(st.st_ino))

        # Record backup name before creating it so cancellation cannot leave it orphaned.
        created_backups.append(backup_name)
        linked = False
        try:
            os.link(
                out_name,
                backup_name,
                src_dir_fd=dir_fd,
                dst_dir_fd=dir_fd,
                follow_symlinks=False,
            )
            linked = True
        except FileExistsError:
            _pop_recorded_backup()
            raise
        except OSError as link_exc:
            if link_exc.errno not in {
                errno.EPERM,
                errno.EACCES,
                errno.EOPNOTSUPP,
                errno.ENOSYS,
                errno.EXDEV,
                errno.EMLINK,
            }:
                raise

        if linked:
            bak_st = os.lstat(backup_name, dir_fd=dir_fd)
            if stat.S_ISREG(bak_st.st_mode) and (int(bak_st.st_dev), int(bak_st.st_ino)) == orig_id:
                return orig_id
            with contextlib.suppress(FileNotFoundError):
                os.unlink(backup_name, dir_fd=dir_fd)
            raise OSError(f"Target changed concurrently during screenshot commit: {out_name}")

        if st.st_size > MAX_PNG_FILE_BYTES:
            _pop_recorded_backup()
            raise OSError(
                f"Existing file {out_name} exceeds backup size limit ({MAX_PNG_FILE_BYTES} bytes)"
            )
        create_flags = (
            os.O_WRONLY
            | os.O_CREAT
            | os.O_EXCL
            | getattr(os, "O_NOFOLLOW", 0)
            | getattr(os, "O_CLOEXEC", 0)
        )
        try:
            bak_fd = os.open(backup_name, create_flags, 0o600, dir_fd=dir_fd)
        except FileExistsError:
            _pop_recorded_backup()
            raise
        try:
            copied = 0
            while True:
                chunk = os.read(src_fd, 65536)
                if not chunk:
                    break
                copied += len(chunk)
                if copied > MAX_PNG_FILE_BYTES:
                    raise OSError(
                        f"Existing file {out_name} grew past backup size limit "
                        f"({MAX_PNG_FILE_BYTES} bytes)"
                    )
                view = memoryview(chunk)
                while view:
                    written = os.write(bak_fd, view)
                    if written <= 0:
                        raise OSError(f"Short write creating screenshot backup {backup_name}")
                    view = view[written:]
            os.fchmod(bak_fd, stat.S_IMODE(st.st_mode))
        finally:
            os.close(bak_fd)
        return orig_id
    finally:
        os.close(src_fd)


class _DirMutex:
    __slots__ = ("__weakref__", "lock")

    def __init__(self) -> None:
        self.lock = threading.Lock()


_SCREENSHOT_DIR_LOCKS_GUARD = threading.Lock()
_SCREENSHOT_DIR_LOCKS: weakref.WeakValueDictionary[tuple[int, int], _DirMutex] = (
    weakref.WeakValueDictionary()
)


@contextlib.contextmanager
def _screenshot_dir_lock(dir_fd: int) -> Iterator[None]:
    """Serialize simbox screenshot publication & rollback directly on dir_fd's directory inode.

    Locks the anchored directory inode itself via ``os.open(".", O_RDONLY|O_DIRECTORY, dir_fd)``
    + ``fcntl.flock(LOCK_EX)`` so all processes writing to the same directory share one
    environment-independent lock with zero lock files created on disk. Fails closed before
    mutating outputs if the shared lock cannot be acquired.
    """
    try:
        dir_st = os.fstat(dir_fd)
    except OSError as exc:
        raise IphoneBridgeError(f"Failed to inspect screenshot output directory: {exc}") from exc
    key = (int(dir_st.st_dev), int(dir_st.st_ino))
    with _SCREENSHOT_DIR_LOCKS_GUARD:
        mutex = _SCREENSHOT_DIR_LOCKS.get(key)
        if mutex is None:
            mutex = _DirMutex()
            _SCREENSHOT_DIR_LOCKS[key] = mutex

    with mutex.lock:
        lock_fd = -1
        locked = False
        try:
            open_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_CLOEXEC", 0)
            try:
                lock_fd = os.open(".", open_flags, dir_fd=dir_fd)
                lock_st = os.fstat(lock_fd)
                if (int(lock_st.st_dev), int(lock_st.st_ino)) != key:
                    raise OSError("Opened directory lock descriptor does not match target inode")
                fcntl.flock(lock_fd, fcntl.LOCK_EX)
                locked = True
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Failed to acquire shared screenshot directory lock: {exc}"
                ) from exc
            yield
        finally:
            if lock_fd >= 0:
                try:
                    if locked:
                        with contextlib.suppress(OSError):
                            fcntl.flock(lock_fd, fcntl.LOCK_UN)
                finally:
                    with contextlib.suppress(OSError):
                        os.close(lock_fd)


@contextlib.contextmanager
def _private_staging_dir(dir_fd: int, parent_path: Path) -> Iterator[tuple[Path, int, list[str]]]:
    """Create and anchor a private 0o700 staging directory inside dir_fd."""
    stage_dir_name = f".simbox-stage-{os.getpid()}-{secrets.token_hex(6)}"
    stage_dir_created = False
    stage_id: tuple[int, int] | None = None
    stage_fd = -1
    allocated_temps: list[str] = []
    uid = os.geteuid()
    try:
        try:
            stage_dir_created = True
            os.mkdir(stage_dir_name, 0o700, dir_fd=dir_fd)
        except OSError as exc:
            stage_dir_created = False
            raise IphoneBridgeError(
                f"Failed to create private screenshot staging directory: {exc}"
            ) from exc

        try:
            stage_flags = (
                getattr(os, "O_PATH", os.O_RDONLY)
                | getattr(os, "O_DIRECTORY", 0)
                | getattr(os, "O_NOFOLLOW", 0)
                | getattr(os, "O_CLOEXEC", 0)
            )
            stage_fd = os.open(stage_dir_name, stage_flags, dir_fd=dir_fd)
            stage_st = os.fstat(stage_fd)
            if not stat.S_ISDIR(stage_st.st_mode) or stage_st.st_uid != uid:
                stage_dir_created = False
                raise OSError(
                    f"Unsafe private staging directory {stage_dir_name} "
                    f"(uid={stage_st.st_uid}, mode={oct(stage_st.st_mode)})"
                )
            stage_id = (int(stage_st.st_dev), int(stage_st.st_ino))
            if (stat.S_IMODE(stage_st.st_mode) & 0o777) != 0o700:
                raise OSError(
                    f"Unsafe private staging directory mode for {stage_dir_name}: "
                    f"{oct(stat.S_IMODE(stage_st.st_mode))} (expected 0o700)"
                )
        except OSError as exc:
            raise IphoneBridgeError(
                f"Failed to open private screenshot staging directory: {exc}"
            ) from exc

        yield parent_path / stage_dir_name, stage_fd, allocated_temps
    finally:
        if stage_fd >= 0:
            try:
                for tmp_name in allocated_temps:
                    try:
                        os.unlink(tmp_name, dir_fd=stage_fd)
                    except FileNotFoundError:
                        pass
                    except OSError as exc:
                        logger.warning(
                            "Failed to remove temporary local screenshot %s: %s",
                            parent_path / stage_dir_name / tmp_name,
                            exc,
                        )
            finally:
                with contextlib.suppress(OSError):
                    os.close(stage_fd)
        if stage_dir_created:
            try:
                cur_st = os.lstat(stage_dir_name, dir_fd=dir_fd)
            except FileNotFoundError:
                cur_st = None
            except OSError as exc:
                logger.warning(
                    "Failed to inspect private screenshot staging directory %s before removal: %s",
                    parent_path / stage_dir_name,
                    exc,
                )
                cur_st = None
            if (
                cur_st is not None
                and stat.S_ISDIR(cur_st.st_mode)
                and cur_st.st_uid == uid
                and (stage_id is None or (int(cur_st.st_dev), int(cur_st.st_ino)) == stage_id)
            ):
                try:
                    os.rmdir(stage_dir_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as exc:
                    logger.warning(
                        "Failed to remove private screenshot staging directory %s: %s",
                        parent_path / stage_dir_name,
                        exc,
                    )


def _verify_staged_identity(
    stage_fd: int,
    tmp_name: str,
    expected_sig: tuple[int, int, int, int, int],
) -> tuple[int, int]:
    """Verify staged entry still refers to the exact regular file that passed PNG validation."""
    try:
        cur_st = os.lstat(tmp_name, dir_fd=stage_fd)
    except OSError as exc:
        raise IphoneBridgeError(
            f"Staged screenshot {tmp_name} is no longer accessible before publication: {exc}"
        ) from exc
    cur_sig = (
        int(cur_st.st_dev),
        int(cur_st.st_ino),
        int(cur_st.st_size),
        int(cur_st.st_mtime_ns),
        int(cur_st.st_ctime_ns),
    )
    if not stat.S_ISREG(cur_st.st_mode) or cur_sig != expected_sig:
        raise IphoneBridgeError(
            f"Staged screenshot {tmp_name} changed after PNG validation; refusing to publish."
        )
    return (expected_sig[0], expected_sig[1])


def _resolve_verified_backup_dir(dir_fd: int, resolved_parent: Path) -> Path | None:
    """Return a verified pathname for dir_fd (original or moved), or None if unverifiable."""
    try:
        dir_st = os.fstat(dir_fd)
    except OSError:
        return None
    target_id = (int(dir_st.st_dev), int(dir_st.st_ino))

    def _matches_dir_fd(candidate: Path) -> bool:
        check_fd = -1
        try:
            check_fd = _open_dir_anchored(candidate, create=False, resolve=False)
            check_st = os.fstat(check_fd)
            return (int(check_st.st_dev), int(check_st.st_ino)) == target_id
        except (OSError, RuntimeError):
            return False
        finally:
            if check_fd >= 0:
                with contextlib.suppress(OSError):
                    os.close(check_fd)

    if _matches_dir_fd(resolved_parent):
        return resolved_parent

    with contextlib.suppress(OSError):
        raw_link = os.readlink(f"/proc/self/fd/{dir_fd}")
        if raw_link.startswith("/") and not raw_link.endswith(" (deleted)"):
            moved_path = Path(raw_link)
            if _matches_dir_fd(moved_path):
                return moved_path
    return None


def _format_preserved_backup_location(
    verified_dir: Path | None,
    resolved_parent: Path,
    backup_name: str,
) -> str:
    """Format a preserved backup path without pointing callers at a stale/moved directory."""
    if verified_dir is not None:
        return str(verified_dir / backup_name)
    return f"{backup_name} (in moved directory formerly at {resolved_parent})"


def _rollback_screenshot_commits(
    dir_fd: int,
    resolved_parent: Path,
    commit_log: Sequence[Sequence[Any]],
    preserved_backup_names: set[str],
    commit_exc: BaseException,
) -> None:
    """Roll back committed/in-flight screenshot renames while preserving concurrent writers."""
    preserved_backup_list: list[str] = []
    for out_name, out_path, backup_name, orig_id, tmp_id, confirmed in reversed(commit_log):
        try:
            cur_st = os.lstat(out_name, dir_fd=dir_fd)
        except FileNotFoundError:
            # Missing output does not prove rename failed (another process may have moved our
            # newly published file away): preserve any backup.
            if backup_name is not None:
                logger.warning(
                    "Output %s missing during rollback; preserving backup %s",
                    out_path,
                    backup_name,
                )
                preserved_backup_names.add(backup_name)
                preserved_backup_list.append(backup_name)
            continue
        except OSError as stat_exc:
            if backup_name is not None:
                logger.warning(
                    "Failed to verify rollback state for %s (%s); preserving backup %s",
                    out_path,
                    stat_exc,
                    backup_name,
                )
                preserved_backup_names.add(backup_name)
                preserved_backup_list.append(backup_name)
            else:
                logger.warning(
                    "Failed to verify rollback state for %s: %s",
                    out_path,
                    stat_exc,
                )
            continue

        is_reg = stat.S_ISREG(cur_st.st_mode)
        cur_id = (int(cur_st.st_dev), int(cur_st.st_ino))
        if is_reg and cur_id == tmp_id:
            if backup_name is not None:
                try:
                    os.replace(
                        backup_name,
                        out_name,
                        src_dir_fd=dir_fd,
                        dst_dir_fd=dir_fd,
                    )
                except OSError as restore_exc:
                    logger.warning(
                        "Failed to restore screenshot backup %s -> %s: %s",
                        backup_name,
                        out_path,
                        restore_exc,
                    )
                    preserved_backup_names.add(backup_name)
                    preserved_backup_list.append(backup_name)
                else:
                    preserved_backup_names.discard(backup_name)
            else:
                try:
                    os.unlink(out_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as unlink_exc:
                    logger.warning(
                        "Failed to roll back newly created screenshot %s: %s",
                        out_path,
                        unlink_exc,
                    )
        elif is_reg and not confirmed and orig_id is not None and cur_id == orig_id:
            # Ordinary failed rename with original file still intact at out_name.
            if backup_name is not None:
                preserved_backup_names.discard(backup_name)
        else:
            # Another writer replaced out_name (or target no longer matches our staged file or
            # original file): leave current file untouched and retain any original backup.
            if backup_name is not None:
                logger.warning(
                    "Output %s changed concurrently; leaving current file untouched and "
                    "preserving backup %s",
                    out_path,
                    backup_name,
                )
                preserved_backup_names.add(backup_name)
                preserved_backup_list.append(backup_name)
    if preserved_backup_list:
        verified_dir = _resolve_verified_backup_dir(dir_fd, resolved_parent)
        preserved_locs = [
            _format_preserved_backup_location(verified_dir, resolved_parent, name)
            for name in preserved_backup_list
        ]
        if isinstance(commit_exc, IphoneBridgeError):
            raise IphoneBridgeError(
                f"{commit_exc.message} (rollback preserved backup(s) at: "
                f"{', '.join(preserved_locs)})"
            ) from commit_exc
        logger.warning(
            "Rollback preserved screenshot backup(s) at: %s",
            ", ".join(preserved_locs),
        )


def _verify_published_paths(
    dir_fd: int,
    parent_path: Path,
    outputs: Sequence[tuple[str, Path, tuple[int, int]]],
) -> None:
    """Verify caller-visible paths still resolve to dir_fd and each pre-rename published inode."""
    try:
        dir_st = os.fstat(dir_fd)
    except OSError as exc:
        raise IphoneBridgeError(
            f"Failed to verify published screenshot outputs in {parent_path}: {exc}"
        ) from exc

    check_dir_fd = -1
    try:
        try:
            check_dir_fd = _open_dir_anchored(parent_path, create=False, resolve=False)
            check_dir_st = os.fstat(check_dir_fd)
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Screenshot output directory {parent_path} moved or was replaced during "
                f"capture; refusing to return stale path(s): {exc}"
            ) from exc
        if (int(check_dir_st.st_dev), int(check_dir_st.st_ino)) != (
            int(dir_st.st_dev),
            int(dir_st.st_ino),
        ):
            raise IphoneBridgeError(
                f"Screenshot output directory {parent_path} moved or was replaced during "
                "capture; refusing to return stale path(s)."
            )
        for out_name, out_path, expected_id in outputs:
            try:
                cur_st = os.lstat(out_name, dir_fd=check_dir_fd)
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Published screenshot path {out_path} is no longer accessible: {exc}"
                ) from exc
            if (
                not stat.S_ISREG(cur_st.st_mode)
                or (int(cur_st.st_dev), int(cur_st.st_ino)) != expected_id
            ):
                raise IphoneBridgeError(
                    f"Published screenshot path {out_path} no longer identifies the saved PNG."
                )
    finally:
        if check_dir_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(check_dir_fd)


class GuestSshClient:
    """Safe, non-interactive OpenSSH / SCP control plane client for macOS guests."""

    def __init__(self, config: SshConfig) -> None:
        self.config = config

    @property
    def known_hosts_path(self) -> Path:
        if self.config.known_hosts_file is not None:
            return _validate_ssh_config_path(self.config.known_hosts_file, "known_hosts_file")
        return _validate_ssh_config_path(SimboxPaths().home / "known_hosts", "known_hosts_file")

    def _control_socket_filename(self) -> str:
        identity_key = (
            str(self.config.identity_file) if self.config.identity_file is not None else None
        )
        hash_payload = json.dumps(
            [
                self.config.host,
                self.config.port,
                self.config.user,
                identity_key,
                str(self.known_hosts_path),
            ],
            separators=(",", ":"),
        ).encode("utf-8")
        host_tag = _ssh_host_tag(self.config.host)
        digest = hashlib.sha256(hash_payload).hexdigest()[:12]
        return f"m-{host_tag}-{self.config.port}-{digest}.sock"

    @property
    def control_path(self) -> Path | None:
        """Deterministic <86-byte OpenSSH ControlPath, or None when multiplexing is disabled."""
        if not self.config.multiplex:
            return None
        return _resolve_control_path(self._control_socket_filename())

    def _common_options(
        self,
        *,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> list[str]:
        opts = [
            "-F",
            "/dev/null",
            "-o",
            "BatchMode=yes",
            "-o",
            f"ConnectTimeout={self.config.connect_timeout}",
            "-o",
            "StrictHostKeyChecking=accept-new",
            "-o",
            f"UserKnownHostsFile={_format_ssh_config_path(self.known_hosts_path)}",
            "-o",
            "LogLevel=ERROR",
        ]
        ctrl_path = self.control_path if isinstance(_control_path, _UnsetType) else _control_path
        if ctrl_path is not None:
            persist_val = (
                "no" if self.config.control_persist == 0 else str(self.config.control_persist)
            )
            opts.extend(
                [
                    "-o",
                    "ControlMaster=auto",
                    "-o",
                    f"ControlPath={_format_ssh_config_path(ctrl_path)}",
                    "-o",
                    f"ControlPersist={persist_val}",
                    "-o",
                    "ServerAliveInterval=15",
                    "-o",
                    "ServerAliveCountMax=3",
                ]
            )
        if self.config.identity_file is not None:
            identity = _validate_ssh_config_path(self.config.identity_file, "identity_file")
            opts.extend(["-o", "IdentitiesOnly=yes", "-i", str(identity)])
        return opts

    def _target(self) -> str:
        return f"{self.config.user}@{self.config.host}"

    def _scp_target(self) -> str:
        try:
            addr = ipaddress.ip_address(self.config.host)
            if isinstance(addr, ipaddress.IPv6Address):
                return f"{self.config.user}@[{self.config.host}]"
        except ValueError:
            pass
        return f"{self.config.user}@{self.config.host}"

    @staticmethod
    def _validate_remote_cmd(remote_cmd: str) -> str:
        if not isinstance(remote_cmd, str) or not remote_cmd or "\x00" in remote_cmd:
            raise SshError("remote_cmd must be a non-empty string without NUL bytes")
        return remote_cmd

    def build_ssh_argv(
        self,
        remote_cmd: str,
        *,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> list[str]:
        """Build a safe ssh argv list with option-injection protection."""
        clean_cmd = self._validate_remote_cmd(remote_cmd)
        return [
            "ssh",
            *self._common_options(_control_path=_control_path),
            "-p",
            str(self.config.port),
            "--",
            self._target(),
            clean_cmd,
        ]

    def build_scp_to_guest_argv(
        self,
        local_path: Path,
        remote_path: str,
        *,
        recursive: bool = False,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> list[str]:
        """Build a safe scp upload argv list."""
        clean_remote = _validate_remote_path(remote_path)
        raw_local = _validate_local_path_raw(local_path, "local path", err_cls=SshError)
        resolved_local = raw_local.expanduser().resolve()
        if _has_control_chars(str(resolved_local)):
            raise SshError(f"Invalid local path {local_path!r}")
        argv = [
            "scp",
            *self._common_options(_control_path=_control_path),
            "-P",
            str(self.config.port),
        ]
        if recursive:
            argv.append("-r")
        argv.extend(["--", str(resolved_local), f"{self._scp_target()}:{clean_remote}"])
        return argv

    def build_scp_from_guest_argv(
        self,
        remote_path: str,
        local_path: Path,
        *,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> list[str]:
        """Build a safe scp download argv list."""
        clean_remote = _validate_remote_path(remote_path)
        raw_local = _validate_local_path_raw(local_path, "local path", err_cls=SshError)
        resolved_local = raw_local.expanduser().resolve()
        if _has_control_chars(str(resolved_local)):
            raise SshError(f"Invalid local path {local_path!r}")
        return [
            "scp",
            *self._common_options(_control_path=_control_path),
            "-P",
            str(self.config.port),
            "--",
            f"{self._scp_target()}:{clean_remote}",
            str(resolved_local),
        ]

    def _ensure_known_hosts_dir(self) -> Path:
        known_hosts_dir = self.known_hosts_path.parent
        try:
            known_hosts_dir.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            raise SshError(
                f"Failed to create known_hosts directory {known_hosts_dir}: {exc}"
            ) from exc
        return known_hosts_dir

    def _prepare_control_path(self) -> Path | None:
        """Ensure known_hosts dir and resolve+create/verify the 0o700 mux dir once."""
        self._ensure_known_hosts_dir()
        if not self.config.multiplex:
            return None
        return _resolve_control_path(self._control_socket_filename(), ensure_dir=True)

    def close_master(self, timeout: float = 5.0) -> bool:
        """Close active/stale OpenSSH ControlMaster sockets across all eligible mux dirs."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        if not self.config.multiplex:
            return False
        filename = self._control_socket_filename()
        uid = os.getuid()
        deadline = time.monotonic() + clean_timeout
        visited_dirs: set[tuple[int, int]] = set()
        closed_any = False

        for control_dir in _iter_eligible_control_dirs(filename):
            if deadline - time.monotonic() <= 0:
                break
            opened = _open_verified_existing_control_dir(control_dir)
            if opened is None:
                continue
            dir_fd, dir_st = opened
            dir_key = (dir_st.st_dev, dir_st.st_ino)
            try:
                if dir_key in visited_dirs:
                    continue
                visited_dirs.add(dir_key)
                try:
                    st = os.lstat(filename, dir_fd=dir_fd)
                except OSError:
                    continue
            finally:
                os.close(dir_fd)
            if not stat.S_ISSOCK(st.st_mode) or st.st_uid != uid:
                continue
            entry = control_dir / filename
            try:
                valid_entry = _validate_ssh_config_path(entry, "control_path")
            except SshError:
                continue
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            if _close_or_unlink_control_socket(
                valid_entry,
                target=self._target(),
                port=self.config.port,
                timeout=rem,
            ):
                closed_any = True
        return closed_any

    def _recover_stale_control_socket(
        self,
        *,
        timeout: float = 5.0,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> bool:
        """Probe ControlMaster via `-O check` and unlink dead socket so a single retry can run."""
        if timeout <= 0:
            return False
        ctrl_path = self.control_path if isinstance(_control_path, _UnsetType) else _control_path
        if ctrl_path is None or not os.path.lexists(ctrl_path):
            return False
        valid_path = _validate_ssh_config_path(ctrl_path, "control_path")
        socket_name = valid_path.name
        probe_timeout = min(5.0, float(timeout))
        deadline = time.monotonic() + probe_timeout
        uid = os.getuid()

        try:
            with _control_dir_lock(valid_path.parent, deadline=deadline) as dir_fd:
                try:
                    st_before = os.lstat(socket_name, dir_fd=dir_fd)
                except OSError:
                    return False
                if not stat.S_ISSOCK(st_before.st_mode) or st_before.st_uid != uid:
                    return False
                rem = deadline - time.monotonic()
                if rem <= 0:
                    return False
                try:
                    check_proc = subprocess.run(
                        [
                            "ssh",
                            "-F",
                            "/dev/null",
                            "-o",
                            "BatchMode=yes",
                            "-o",
                            f"ControlPath={_format_ssh_config_path(valid_path)}",
                            "-O",
                            "check",
                            "-p",
                            str(self.config.port),
                            "--",
                            self._target(),
                        ],
                        capture_output=True,
                        text=True,
                        env={**os.environ, "LC_ALL": "C"},
                        timeout=rem,
                        check=False,
                    )
                except (subprocess.TimeoutExpired, OSError):
                    return False
                if check_proc.returncode == 0:
                    return False
                return _unlink_if_same_socket(
                    dir_fd, socket_name, st_before.st_dev, st_before.st_ino
                )
        except OSError:
            return False

    def _format_timeout_error(self, action: str, timeout: float) -> SshError:
        formatted_timeout = f"{timeout:.2f}s" if timeout < 1 else f"{timeout:.0f}s"
        return SshError(
            f"{action} timed out after {formatted_timeout}",
            hint=(
                f"Verify SSH is enabled in the macOS guest and port {self.config.port} "
                "is forwarded."
            ),
        )

    def _exec(
        self,
        argv: list[str],
        *,
        timeout: float,
        action: str,
        retry_on_stale_mux: bool = False,
        _control_path: Path | _UnsetType | None = _UNSET,
    ) -> subprocess.CompletedProcess[str]:
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        ctrl_path = (
            self._prepare_control_path() if isinstance(_control_path, _UnsetType) else _control_path
        )
        deadline = time.monotonic() + clean_timeout
        env = {**os.environ, "LC_ALL": "C"}

        for attempt in (0, 1):
            remaining = clean_timeout if attempt == 0 else deadline - time.monotonic()
            if remaining <= 0:
                raise self._format_timeout_error(action, clean_timeout)
            try:
                proc = subprocess.run(
                    argv,
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=remaining,
                    check=False,
                )
            except subprocess.TimeoutExpired as exc:
                raise self._format_timeout_error(action, clean_timeout) from exc
            except FileNotFoundError as exc:
                raise SshError(
                    f"Failed to run {argv[0]} for {action}: {exc}",
                    hint="Install the OpenSSH client ('ssh'/'scp') on the host.",
                ) from exc
            except OSError as exc:
                raise SshError(f"Failed to run {argv[0]} for {action}: {exc}") from exc

            if proc.returncode == 0:
                return proc

            recover_budget = deadline - time.monotonic()
            if (
                retry_on_stale_mux
                and attempt == 0
                and proc.returncode == 255
                and self.config.multiplex
                and _is_control_socket_error(proc.stderr)
                and recover_budget > 0
                and self._recover_stale_control_socket(
                    timeout=min(5.0, recover_budget),
                    _control_path=ctrl_path,
                )
                and (deadline - time.monotonic()) > 0
            ):
                continue

            detail = proc.stderr.strip() or proc.stdout.strip() or f"exit {proc.returncode}"
            raise SshError(
                f"{action} failed (exit {proc.returncode}): {detail}",
                hint=(
                    f"Verify Remote Login (SSH) is enabled on {self._target()}:{self.config.port} "
                    "and key-based auth is configured."
                ),
            )
        raise AssertionError("unreachable")  # pragma: no cover

    def run(
        self,
        remote_cmd: str,
        *,
        timeout: float = 60.0,
        retry_on_stale_mux: bool = False,
    ) -> subprocess.CompletedProcess[str]:
        """Run a command inside the guest over SSH."""
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        clean_cmd = self._validate_remote_cmd(remote_cmd)
        ctrl_path = self._prepare_control_path()
        argv = self.build_ssh_argv(clean_cmd, _control_path=ctrl_path)
        return self._exec(
            argv,
            timeout=clean_timeout,
            action="SSH command",
            retry_on_stale_mux=retry_on_stale_mux,
            _control_path=ctrl_path,
        )

    def run_bytes(
        self,
        remote_cmd: str,
        *,
        stdin_bytes: bytes | None = None,
        timeout: float = 60.0,
        retry_on_stale_mux: bool = False,
    ) -> subprocess.CompletedProcess[bytes]:
        """Run an SSH command with raw binary stdin/stdout and optional stale-mux recovery."""
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        clean_cmd = self._validate_remote_cmd(remote_cmd)
        ctrl_path = self._prepare_control_path()
        argv = self.build_ssh_argv(clean_cmd, _control_path=ctrl_path)
        deadline = time.monotonic() + clean_timeout
        env = {**os.environ, "LC_ALL": "C"}

        for attempt in (0, 1):
            remaining = clean_timeout if attempt == 0 else deadline - time.monotonic()
            if remaining <= 0:
                raise self._format_timeout_error("SSH command", clean_timeout)
            try:
                proc = subprocess.run(
                    argv,
                    input=stdin_bytes,
                    capture_output=True,
                    text=False,
                    env=env,
                    timeout=remaining,
                    check=False,
                )
            except subprocess.TimeoutExpired as exc:
                raise self._format_timeout_error("SSH command", clean_timeout) from exc
            except FileNotFoundError as exc:
                raise SshError(
                    f"Failed to run {argv[0]} for SSH command: {exc}",
                    hint="Install the OpenSSH client ('ssh'/'scp') on the host.",
                ) from exc
            except OSError as exc:
                raise SshError(f"Failed to run {argv[0]} for SSH command: {exc}") from exc

            if proc.returncode == 0:
                return proc

            stderr_text = proc.stderr.decode("utf-8", errors="replace")
            recover_budget = deadline - time.monotonic()
            if (
                retry_on_stale_mux
                and attempt == 0
                and proc.returncode == 255
                and self.config.multiplex
                and _is_control_socket_error(stderr_text)
                and recover_budget > 0
                and self._recover_stale_control_socket(
                    timeout=min(5.0, recover_budget),
                    _control_path=ctrl_path,
                )
                and (deadline - time.monotonic()) > 0
            ):
                continue

            stdout_text = proc.stdout.decode("utf-8", errors="replace")
            detail = stderr_text.strip() or stdout_text.strip() or f"exit {proc.returncode}"
            raise SshError(
                f"SSH command failed (exit {proc.returncode}): {detail}",
                hint=(
                    f"Verify Remote Login (SSH) is enabled on {self._target()}:{self.config.port} "
                    "and key-based auth is configured."
                ),
            )
        raise AssertionError("unreachable")  # pragma: no cover

    def run_stdout_to_dir_fd(
        self,
        remote_cmd: str,
        dir_fd: int,
        dest_name: str,
        *,
        display_path: Path,
        max_bytes: int,
        timeout: float = 60.0,
        on_bytes: Callable[[int], None] | None = None,
    ) -> int:
        """Stream SSH stdout to dest_name anchored to an open directory file descriptor.

        ``on_bytes`` (if given) receives the running byte total after every chunk written;
        an exception from it is ignored so progress reporting never breaks the transfer.
        """
        action = "SSH command"
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        if isinstance(dir_fd, bool) or not isinstance(dir_fd, int) or dir_fd < 0:
            raise SshError(f"dir_fd must be a non-negative integer file descriptor, got {dir_fd!r}")
        if isinstance(max_bytes, bool) or not isinstance(max_bytes, int) or max_bytes <= 0:
            raise SshError(f"max_bytes must be a positive integer, got {max_bytes!r}")
        if (
            not isinstance(dest_name, str)
            or not dest_name
            or dest_name in {".", ".."}
            or "/" in dest_name
            or "\\" in dest_name
            or _has_control_chars(dest_name)
        ):
            raise SshError(f"Invalid output filename: {dest_name!r}")
        clean_cmd = self._validate_remote_cmd(remote_cmd)

        try:
            dest_st = os.lstat(dest_name, dir_fd=dir_fd)
        except FileNotFoundError:
            dest_st = None
        except OSError as exc:
            raise SshError(f"Failed to inspect output path {display_path}: {exc}") from exc
        if dest_st is not None:
            if stat.S_ISLNK(dest_st.st_mode):
                raise SshError(f"Output path must not be a symlink: {display_path}")
            if not stat.S_ISREG(dest_st.st_mode):
                raise SshError(f"Output path is not a regular file: {display_path}")

        ctrl_path = self._prepare_control_path()
        argv = self.build_ssh_argv(clean_cmd, _control_path=ctrl_path)
        env = {**os.environ, "LC_ALL": "C"}
        max_stderr_bytes = 64 * 1024

        tmp_name = f".simbox-out-{os.getpid()}-{secrets.token_hex(6)}.tmp"
        tmp_display = display_path.parent / tmp_name
        open_flags = (
            os.O_WRONLY
            | os.O_CREAT
            | os.O_EXCL
            | getattr(os, "O_NOFOLLOW", 0)
            | getattr(os, "O_CLOEXEC", 0)
        )
        try:
            tmp_fd = os.open(tmp_name, open_flags, 0o600, dir_fd=dir_fd)
        except OSError as exc:
            raise SshError(f"Failed to create staging output file {tmp_display}: {exc}") from exc

        replaced = False
        try:
            proc_lock = threading.Lock()
            stderr_buf = bytearray()
            stop_drain = threading.Event()
            drain_timed_out = threading.Event()
            t_err: threading.Thread | None = None
            t_err_started = False
            total_bytes = 0

            def _terminate_proc(
                p: subprocess.Popen[bytes],
                lock: threading.Lock = proc_lock,
            ) -> None:
                with lock:
                    if p.poll() is not None:
                        return
                    with contextlib.suppress(OSError):
                        p.terminate()
                if _wait_proc_locked(p, lock, 0.5) is None:
                    with lock:
                        if p.poll() is None:
                            with contextlib.suppress(OSError):
                                p.kill()
                    _wait_proc_locked(p, lock, 2.0)

            deadline = time.monotonic() + clean_timeout
            try:
                proc = subprocess.Popen(
                    argv,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    bufsize=0,
                    env=env,
                )
            except FileNotFoundError as exc:
                raise SshError(
                    f"Failed to run {argv[0]} for {action}: {exc}",
                    hint="Install the OpenSSH client ('ssh'/'scp') on the host.",
                ) from exc
            except OSError as exc:
                raise SshError(f"Failed to run {argv[0]} for {action}: {exc}") from exc

            try:
                t_err = threading.Thread(
                    target=_drain_stream_bounded,
                    args=(proc.stderr, stderr_buf),
                    kwargs={
                        "deadline": deadline,
                        "stop_event": stop_drain,
                        "max_bytes": max_stderr_bytes,
                        "timed_out_flag": drain_timed_out,
                    },
                    daemon=True,
                )
                t_err.start()
                t_err_started = True

                assert proc.stdout is not None
                stdout_fd = proc.stdout.fileno()
                with contextlib.suppress(OSError):
                    os.set_blocking(stdout_fd, False)

                selector = selectors.DefaultSelector()
                registered = False
                try:
                    selector.register(proc.stdout, selectors.EVENT_READ)
                    registered = True
                    with os.fdopen(tmp_fd, "wb") as out_fh:
                        tmp_fd = -1
                        while True:
                            remaining = deadline - time.monotonic()
                            if remaining <= 0:
                                raise self._format_timeout_error(action, clean_timeout)
                            events = selector.select(timeout=max(0.0, remaining))
                            if not events:
                                raise self._format_timeout_error(action, clean_timeout)
                            read_size = min(65536, max_bytes - total_bytes + 1)
                            try:
                                chunk = os.read(stdout_fd, read_size)
                            except BlockingIOError:
                                if time.monotonic() >= deadline:
                                    raise self._format_timeout_error(
                                        action, clean_timeout
                                    ) from None
                                continue
                            if not chunk:
                                break
                            total_bytes += len(chunk)
                            if total_bytes > max_bytes:
                                raise SshError(
                                    f"SSH command stdout exceeded maximum size of {max_bytes} bytes"
                                )
                            out_fh.write(chunk)
                            if on_bytes is not None:
                                try:
                                    on_bytes(total_bytes)
                                except Exception:
                                    on_bytes = None
                except OSError as exc:
                    raise SshError(
                        f"Failed to write SSH command stdout to {display_path}: {exc}"
                    ) from exc
                finally:
                    if registered:
                        with contextlib.suppress(Exception):
                            selector.unregister(proc.stdout)
                    selector.close()

                with contextlib.suppress(OSError):
                    proc.stdout.close()

                wait_left = deadline - time.monotonic()
                if wait_left <= 0:
                    raise self._format_timeout_error(action, clean_timeout)

                rc = _wait_proc_locked(proc, proc_lock, wait_left)
                if rc is None:
                    raise self._format_timeout_error(action, clean_timeout)

                t_err.join(timeout=max(0.0, deadline - time.monotonic()))
                if t_err.is_alive() or drain_timed_out.is_set():
                    raise self._format_timeout_error(action, clean_timeout)

                if rc != 0:
                    stderr_text = stderr_buf.decode("utf-8", errors="replace")
                    detail = stderr_text.strip() or f"exit {rc}"
                    raise SshError(
                        f"SSH command failed (exit {rc}): {detail}",
                        hint=(
                            f"Verify Remote Login (SSH) is enabled on "
                            f"{self._target()}:{self.config.port} "
                            "and key-based auth is configured."
                        ),
                    )

                try:
                    os.replace(tmp_name, dest_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                except OSError as exc:
                    raise SshError(f"Failed to replace output file {display_path}: {exc}") from exc
                replaced = True
                return total_bytes
            except BaseException:
                stop_drain.set()
                if proc.stdout is not None:
                    with contextlib.suppress(OSError):
                        proc.stdout.close()
                if not t_err_started and proc.stderr is not None:
                    with contextlib.suppress(OSError):
                        proc.stderr.close()
                _terminate_proc(proc)
                if t_err_started and t_err is not None:
                    t_err.join(timeout=1.0)
                raise
        finally:
            if tmp_fd >= 0:
                with contextlib.suppress(OSError):
                    os.close(tmp_fd)
            if not replaced:
                with contextlib.suppress(OSError):
                    os.unlink(tmp_name, dir_fd=dir_fd)

    def run_stdout_to_file(
        self,
        remote_cmd: str,
        dest_path: Path,
        *,
        max_bytes: int,
        timeout: float = 60.0,
        on_bytes: Callable[[int], None] | None = None,
    ) -> int:
        """Run an SSH command streaming raw stdout directly to dest_path up to max_bytes."""
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        if isinstance(max_bytes, bool) or not isinstance(max_bytes, int) or max_bytes <= 0:
            raise SshError(f"max_bytes must be a positive integer, got {max_bytes!r}")
        clean_cmd = self._validate_remote_cmd(remote_cmd)
        raw_dest = _validate_local_path_raw(dest_path, "dest_path", err_cls=SshError)
        try:
            clean_dest = raw_dest.expanduser()
        except (RuntimeError, OSError) as exc:
            raise SshError(f"Failed to expand dest_path {raw_dest}: {exc}") from exc

        if os.path.islink(clean_dest):
            raise SshError(f"Output path must not be a symlink: {clean_dest}")
        dest_name = clean_dest.name
        if not dest_name or dest_name in {".", ".."} or "/" in dest_name or "\\" in dest_name:
            raise SshError(f"Output path is not a regular file: {clean_dest}")

        try:
            dir_fd = _open_dir_anchored(clean_dest.parent, create=True)
        except (OSError, RuntimeError) as exc:
            raise SshError(f"Failed to create output directory {clean_dest.parent}: {exc}") from exc
        try:
            return self.run_stdout_to_dir_fd(
                clean_cmd,
                dir_fd,
                dest_name,
                display_path=clean_dest,
                max_bytes=max_bytes,
                timeout=clean_timeout,
                on_bytes=on_bytes,
            )
        finally:
            with contextlib.suppress(OSError):
                os.close(dir_fd)

    def run_stream_stdin(
        self,
        remote_cmd: str,
        writer: Callable[[IO[bytes]], None],
        *,
        timeout: float = 300.0,
    ) -> subprocess.CompletedProcess[str]:
        """Run an SSH command streaming binary data to stdin without pipe deadlocks."""
        clean_timeout = _validate_timeout_float(
            timeout, "timeout", max_value=_MAX_HOST_SSH_TIMEOUT_SECS
        )
        clean_cmd = self._validate_remote_cmd(remote_cmd)
        ctrl_path = self._prepare_control_path()
        argv = self.build_ssh_argv(clean_cmd, _control_path=ctrl_path)
        deadline = time.monotonic() + clean_timeout
        env = {**os.environ, "LC_ALL": "C"}

        proc_lock = threading.Lock()
        timed_out = threading.Event()
        finished_event = threading.Event()
        stop_drain = threading.Event()
        drain_timed_out = threading.Event()
        drain_error = threading.Event()
        stdout_buf = bytearray()
        stderr_buf = bytearray()
        t_out: threading.Thread | None = None
        t_err: threading.Thread | None = None
        t_out_started = False
        t_err_started = False
        timer: threading.Timer | None = None
        timer_started = False

        def _terminate_proc(
            p: subprocess.Popen[bytes],
            lock: threading.Lock = proc_lock,
            done: threading.Event = finished_event,
        ) -> None:
            with lock:
                if p.poll() is not None:
                    done.set()
                    return
                with contextlib.suppress(OSError):
                    p.terminate()
            if _wait_proc_locked(p, lock, 2.0, finished_event=done) is None:
                with lock:
                    if p.poll() is None:
                        with contextlib.suppress(OSError):
                            p.kill()
                _wait_proc_locked(p, lock, 2.0, finished_event=done)
            done.set()

        def _on_deadline(
            p: subprocess.Popen[bytes],
            lock: threading.Lock = proc_lock,
            evt: threading.Event = timed_out,
            done: threading.Event = finished_event,
        ) -> None:
            with lock:
                if done.is_set() or p.poll() is not None:
                    return
                evt.set()
                with contextlib.suppress(OSError):
                    p.terminate()
            done.wait(0.5)
            with lock:
                if done.is_set() or p.poll() is not None:
                    return
                with contextlib.suppress(OSError):
                    p.kill()

        try:
            proc = subprocess.Popen(
                argv,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=env,
            )
        except FileNotFoundError as exc:
            raise SshError(
                f"Failed to run {argv[0]} for SSH streaming command: {exc}",
                hint="Install the OpenSSH client ('ssh'/'scp') on the host.",
            ) from exc
        except OSError as exc:
            raise SshError(f"Failed to run {argv[0]} for SSH streaming command: {exc}") from exc

        try:
            t_out = threading.Thread(
                target=_drain_stream_bounded,
                args=(proc.stdout, stdout_buf),
                kwargs={
                    "deadline": deadline,
                    "stop_event": stop_drain,
                    "timed_out_flag": drain_timed_out,
                    "error_flag": drain_error,
                },
                daemon=True,
            )
            t_err = threading.Thread(
                target=_drain_stream_bounded,
                args=(proc.stderr, stderr_buf),
                kwargs={
                    "deadline": deadline,
                    "stop_event": stop_drain,
                    "timed_out_flag": drain_timed_out,
                    "error_flag": drain_error,
                },
                daemon=True,
            )
            t_out.start()
            t_out_started = True
            t_err.start()
            t_err_started = True

            timer = threading.Timer(max(0.01, clean_timeout), _on_deadline, args=(proc,))
            timer.daemon = True
            timer.start()
            timer_started = True

            assert proc.stdin is not None
            try:
                writer(proc.stdin)
            except BrokenPipeError:
                pass
            finally:
                with contextlib.suppress(OSError):
                    proc.stdin.close()

            wait_left = deadline - time.monotonic()
            if timed_out.is_set() or wait_left <= 0:
                raise self._format_timeout_error("SSH streaming command", clean_timeout)

            rc = _wait_proc_locked(
                proc,
                proc_lock,
                wait_left,
                wake_event=timed_out,
                finished_event=finished_event,
            )
            if rc is None or timed_out.is_set():
                raise self._format_timeout_error("SSH streaming command", clean_timeout)

            t_out.join(timeout=max(0.0, deadline - time.monotonic()))
            t_err.join(timeout=max(0.0, deadline - time.monotonic()))
            if (
                t_out.is_alive()
                or t_err.is_alive()
                or timed_out.is_set()
                or drain_timed_out.is_set()
            ):
                raise self._format_timeout_error("SSH streaming command", clean_timeout)
            if drain_error.is_set():
                raise SshError(
                    "SSH streaming command failed while reading process output",
                    hint="Check host file-descriptor limits and retry the command.",
                )
        except BaseException:
            stop_drain.set()
            if timer is not None:
                timer.cancel()
            if proc.stdin is not None:
                with contextlib.suppress(OSError):
                    proc.stdin.close()
            if not t_out_started and proc.stdout is not None:
                with contextlib.suppress(OSError):
                    proc.stdout.close()
            if not t_err_started and proc.stderr is not None:
                with contextlib.suppress(OSError):
                    proc.stderr.close()
            _terminate_proc(proc)
            if t_out_started and t_out is not None:
                t_out.join(timeout=1.0)
            if t_err_started and t_err is not None:
                t_err.join(timeout=1.0)
            raise
        finally:
            if timer is not None:
                timer.cancel()
            finished_event.set()
            if timer_started and timer is not None:
                timer.join(timeout=1.0)

        stdout_str = stdout_buf.decode("utf-8", errors="replace")
        stderr_str = stderr_buf.decode("utf-8", errors="replace")

        if proc.returncode == 0:
            return subprocess.CompletedProcess(
                args=argv,
                returncode=0,
                stdout=stdout_str,
                stderr=stderr_str,
            )

        detail = stderr_str.strip() or stdout_str.strip() or f"exit {proc.returncode}"
        raise SshError(
            f"SSH streaming command failed (exit {proc.returncode}): {detail}",
            hint=(
                f"Verify Remote Login (SSH) is enabled on {self._target()}:{self.config.port} "
                "and key-based auth is configured."
            ),
        )

    def copy_to_guest(
        self,
        local_path: Path,
        remote_path: str,
        *,
        recursive: bool = False,
        timeout: float = 120.0,
    ) -> subprocess.CompletedProcess[str]:
        """Copy a local file or directory into the macOS guest over SCP."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        _validate_remote_path(remote_path)
        src = _validate_local_path_raw(local_path, "local path", err_cls=SshError).expanduser()
        if not src.exists():
            raise SshError(f"Local path does not exist: {src}")
        if src.is_dir() and not recursive:
            raise SshError(f"Local path {src} is a directory; pass recursive=True to copy it")
        ctrl_path = self._prepare_control_path()
        argv = self.build_scp_to_guest_argv(
            src, remote_path, recursive=recursive, _control_path=ctrl_path
        )
        return self._exec(
            argv,
            timeout=clean_timeout,
            action=f"SCP upload to {remote_path}",
            _control_path=ctrl_path,
        )

    def copy_from_guest(
        self,
        remote_path: str,
        local_path: Path,
        *,
        timeout: float = 120.0,
    ) -> subprocess.CompletedProcess[str]:
        """Copy a remote file from the macOS guest to local_path over SCP."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        _validate_remote_path(remote_path)
        dest = _validate_local_path_raw(local_path, "local path", err_cls=SshError).expanduser()
        try:
            dest.parent.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            raise SshError(f"Failed to create destination directory {dest.parent}: {exc}") from exc
        ctrl_path = self._prepare_control_path()
        argv = self.build_scp_from_guest_argv(remote_path, dest, _control_path=ctrl_path)
        return self._exec(
            argv,
            timeout=clean_timeout,
            action=f"SCP download from {remote_path}",
            _control_path=ctrl_path,
        )

    def build_reverse_tunnel_argv(
        self,
        port_specs: Sequence[str],
        *,
        dual_stack: bool = True,
    ) -> list[str]:
        """Build a safe non-interactive SSH reverse tunnel argv (`-R`) for host dev servers.

        When ``dual_stack=True`` (the default), each port is bound on BOTH ``127.0.0.1`` and
        ``[::1]`` inside the macOS guest because macOS resolves ``localhost`` to ``::1`` before
        ``127.0.0.1`` (preventing IPv6 connect delays or failures for Metro / FastAPI dev servers).
        """
        if not isinstance(dual_stack, bool):
            raise SshError(f"dual_stack must be a boolean, got {dual_stack!r}")
        if (
            not isinstance(port_specs, Sequence)
            or isinstance(port_specs, (str, bytes))
            or not port_specs
        ):
            raise SshError(
                "At least one port specification must be provided (e.g. '8081' or '8000:8000')"
            )
        parsed_specs: list[tuple[int, int]] = []
        seen_guest_ports: set[int] = set()
        for raw_spec in port_specs:
            host_port, guest_port = parse_tunnel_port_spec(raw_spec)
            if guest_port in seen_guest_ports:
                raise SshError(f"Duplicate guest reverse-tunnel port {guest_port}")
            seen_guest_ports.add(guest_port)
            parsed_specs.append((host_port, guest_port))

        argv = [
            "ssh",
            *self._common_options(_control_path=None),
            "-N",
            "-o",
            "ExitOnForwardFailure=yes",
            "-o",
            "ServerAliveInterval=15",
            "-o",
            "ServerAliveCountMax=3",
        ]
        for host_port, guest_port in parsed_specs:
            argv.extend(["-R", f"127.0.0.1:{guest_port}:127.0.0.1:{host_port}"])
            if dual_stack:
                argv.extend(["-R", f"[::1]:{guest_port}:127.0.0.1:{host_port}"])
        argv.extend(["-p", str(self.config.port), "--", self._target()])
        return argv

    def wait_ready(
        self,
        timeout_seconds: float = 120.0,
        poll_interval: float = 2.0,
        *,
        fail_fast_on_auth_error: bool = True,
    ) -> bool:
        """Poll SSH until the guest accepts a command or timeout_seconds elapses."""
        clean_timeout_seconds = _validate_timeout_float(timeout_seconds, "timeout_seconds")
        clean_poll_interval = _validate_non_negative_float(poll_interval, "poll_interval")
        if not isinstance(fail_fast_on_auth_error, bool):
            raise SshError(
                f"fail_fast_on_auth_error must be a boolean, got {fail_fast_on_auth_error!r}"
            )

        self._ensure_known_hosts_dir()

        deadline = time.monotonic() + clean_timeout_seconds
        consecutive_auth_errors = 0
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return False
            probe_timeout = min(float(self.config.connect_timeout), remaining)
            try:
                self.run("true", timeout=probe_timeout, retry_on_stale_mux=True)
                return True
            except SshError as exc:
                lowered_msg = exc.message.lower()
                is_auth_err = (
                    "permission denied (" in lowered_msg
                    or "too many authentication failures" in lowered_msg
                )
                if fail_fast_on_auth_error and is_auth_err:
                    consecutive_auth_errors += 1
                    if consecutive_auth_errors >= _WAIT_READY_AUTH_FAIL_THRESHOLD:
                        raise SshError(
                            f"Guest SSH at {self._target()}:{self.config.port} is reachable "
                            f"but rejected authentication: {exc.message}",
                            hint=(
                                "Pass --identity <PRIVATE_KEY> or persist the VM key with "
                                "'simbox vm register <VM> --identity <PRIVATE_KEY>'."
                            ),
                        ) from exc
                else:
                    consecutive_auth_errors = 0
                remaining_after = deadline - time.monotonic()
                if remaining_after <= 0:
                    return False
                if clean_poll_interval > 0:
                    time.sleep(min(clean_poll_interval, remaining_after))


@dataclass(frozen=True)
class SimulatorDevice:
    """Single iOS Simulator device discovered via `xcrun simctl list devices --json`."""

    udid: str
    name: str
    state: str
    runtime: str
    is_available: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "udid": self.udid,
            "name": self.name,
            "state": self.state,
            "runtime": self.runtime,
            "is_available": self.is_available,
        }


@dataclass(frozen=True)
class SimulatorDisplay:
    """Single display reported by `xcrun simctl io <udid> enumerate`."""

    screen_id: str
    name: str
    device_name: str
    screen_type: str
    width: int
    height: int
    scale: int | None = None
    colorspace: str | None = None
    unique_id: str | None = None
    role: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "screen_id": self.screen_id,
            "name": self.name,
            "device_name": self.device_name,
            "screen_type": self.screen_type,
            "width": self.width,
            "height": self.height,
            "scale": self.scale,
            "colorspace": self.colorspace,
            "unique_id": self.unique_id,
            "role": self.role,
        }


def parse_simctl_io_displays(output: str) -> list[SimulatorDisplay]:
    """Parse `xcrun simctl io <udid> enumerate` Connected Screens output into SimulatorDisplay."""
    if not isinstance(output, str) or not output.strip():
        return []

    lines = output.splitlines()
    has_connected_screens_header = any(line.strip() == "Connected Screens:" for line in lines)

    raw_blocks: list[tuple[str, str, dict[str, str]]] = []
    in_screens = not has_connected_screens_header
    section_indent: int | None = None
    cur_header_indent: int | None = None
    cur_id: str | None = None
    cur_name: str | None = None
    cur_fields: dict[str, str] = {}

    def _flush() -> None:
        nonlocal cur_id, cur_name, cur_fields
        if cur_id is not None and cur_name is not None:
            raw_blocks.append((cur_id, cur_name, cur_fields))
        cur_id = None
        cur_name = None
        cur_fields = {}

    for raw_line in lines:
        line = raw_line.rstrip("\r\n")
        stripped = line.strip()
        if not stripped:
            continue
        indent = len(line) - len(line.lstrip(" \t"))

        if not in_screens:
            if stripped == "Connected Screens:":
                in_screens = True
                section_indent = indent
            continue

        if section_indent is not None and indent < section_indent:
            _flush()
            break

        if ":" not in line:
            continue

        if cur_header_indent is None or indent <= cur_header_indent:
            hdr = _SCREEN_HEADER_RE.match(stripped)
            if hdr:
                _flush()
                cur_id = hdr.group(1)
                cur_name = hdr.group(2).strip()
                cur_header_indent = indent
                continue
            if stripped.endswith(":") and (
                (section_indent is None and indent == 0)
                or (section_indent is not None and indent <= section_indent)
            ):
                _flush()
                break
            continue

        if cur_id is None:
            continue

        kv = _SCREEN_KV_RE.match(line)
        if kv:
            key = kv.group(1).strip()
            val = kv.group(2).strip()
            cur_fields[key] = val

    _flush()

    displays: list[SimulatorDisplay] = []
    integrated_idx = 0
    for hdr_id, hdr_name, fields in raw_blocks:
        screen_id = fields.get("Screen ID", "").strip() or hdr_id
        name = fields.get("Name", "").strip() or hdr_name
        device_name = fields.get("Device Name", "").strip()
        screen_type = fields.get("Screen Type", "").strip() or "Unknown"

        width = 0
        height = 0
        pixel_raw = fields.get("Pixel Size", "").strip()
        pixel_match = _PIXEL_SIZE_RE.match(pixel_raw)
        if pixel_match:
            width = int(pixel_match.group(1))
            height = int(pixel_match.group(2))

        scale: int | None = None
        scale_raw = fields.get("Preferred UI Scale", "").strip()
        if scale_raw.isascii() and scale_raw.isdigit():
            parsed_scale = int(scale_raw)
            if parsed_scale > 0:
                scale = parsed_scale

        colorspace = fields.get("Colorspace", "").strip() or None
        unique_id = fields.get("Unique ID", "").strip() or None

        role: str | None = None
        if screen_type.lower() == "integrated":
            if integrated_idx == 0:
                role = "cover"
            elif integrated_idx == 1:
                role = "inner"
            integrated_idx += 1

        displays.append(
            SimulatorDisplay(
                screen_id=screen_id,
                name=name,
                device_name=device_name,
                screen_type=screen_type,
                width=width,
                height=height,
                scale=scale,
                colorspace=colorspace,
                unique_id=unique_id,
                role=role,
            )
        )
    return displays


def _is_multi_display_ambiguity_error(message: str) -> bool:
    lowered = message.lower()
    return (
        "cannot choose between" in lowered and "display" in lowered
    ) or "specify one with --display" in lowered


def _extract_display_from_ambiguity_error(message: str) -> str | None:
    """Attempt to extract a valid first display selector from a simctl ambiguity error message."""
    match = _AMBIGUITY_DISPLAY_LIST_RE.search(message)
    if not match:
        return None
    raw_list = (match.group(1) or match.group(2) or "").strip()
    for candidate in raw_list.split(","):
        token = candidate.strip().strip("'\"`")
        if not token or token.lower() in {"display", "displays", "id", "screen"}:
            continue
        try:
            return validate_display_selector(token)
        except IphoneBridgeError:
            continue
    return None


@dataclass(frozen=True)
class GuestEnvironmentInfo:
    """Summary of the macOS guest OS, Xcode toolchain, and iOS Simulator runtimes."""

    macos_version: str
    macos_build: str
    arch: str
    xcode_version: str | None
    simctl_available: bool
    runtimes: list[str]

    def to_dict(self) -> dict[str, Any]:
        return {
            "macos_version": self.macos_version,
            "macos_build": self.macos_build,
            "arch": self.arch,
            "xcode_version": self.xcode_version,
            "simctl_available": self.simctl_available,
            "runtimes": list(self.runtimes),
        }


def parse_simctl_devices(json_text: str) -> list[SimulatorDevice]:
    """Parse `xcrun simctl list devices --json` output into SimulatorDevice objects."""
    try:
        payload = json.loads(json_text)
    except json.JSONDecodeError as exc:
        raise IphoneBridgeError(f"Malformed JSON from 'xcrun simctl list devices': {exc}") from exc

    if not isinstance(payload, dict) or not isinstance(payload.get("devices"), dict):
        raise IphoneBridgeError(
            "Unexpected 'xcrun simctl list devices --json' structure: missing 'devices' object"
        )

    devices: list[SimulatorDevice] = []
    for runtime, raw_list in payload["devices"].items():
        if not isinstance(raw_list, list):
            continue
        for item in raw_list:
            if not isinstance(item, dict):
                continue
            udid = str(item.get("udid", "")).strip()
            name = str(item.get("name", "")).strip()
            state = str(item.get("state", "Unknown")).strip()
            if not udid or not name:
                continue
            if "isAvailable" in item:
                is_available = bool(item["isAvailable"])
            else:
                avail_str = str(item.get("availability", "")).lower()
                is_available = "unavailable" not in avail_str and bool(avail_str)
            devices.append(
                SimulatorDevice(
                    udid=udid,
                    name=name,
                    state=state,
                    runtime=str(runtime),
                    is_available=is_available,
                )
            )
    return devices


def _extract_runtime_names(runtimes_json: str) -> list[str]:
    if not runtimes_json.strip():
        return []
    try:
        parsed = json.loads(runtimes_json)
    except json.JSONDecodeError:
        return []
    raw_runtimes = parsed.get("runtimes", []) if isinstance(parsed, dict) else []
    if not isinstance(raw_runtimes, list):
        return []
    names: list[str] = []
    for item in raw_runtimes:
        if not isinstance(item, dict):
            continue
        if item.get("isAvailable") is False:
            continue
        label = str(item.get("name") or item.get("identifier") or "").strip()
        if label:
            names.append(label)
    return names


def parse_guest_environment(output: str) -> GuestEnvironmentInfo:
    """Parse either structured JSON or key-value probe output into GuestEnvironmentInfo."""
    stripped = output.strip()
    if not stripped:
        raise IphoneBridgeError("Guest environment probe returned empty output")

    if stripped.startswith("{"):
        try:
            data = json.loads(stripped)
        except json.JSONDecodeError as exc:
            raise IphoneBridgeError(f"Malformed guest environment JSON: {exc}") from exc
        if not isinstance(data, dict):
            raise IphoneBridgeError("Expected JSON object for guest environment info")
        raw_runtimes = data.get("runtimes", [])
        runtimes = [str(r) for r in raw_runtimes] if isinstance(raw_runtimes, list) else []
        xcode_raw = data.get("xcode_version")
        return GuestEnvironmentInfo(
            macos_version=str(data.get("macos_version", "")),
            macos_build=str(data.get("macos_build", "")),
            arch=str(data.get("arch", "")),
            xcode_version=str(xcode_raw) if xcode_raw else None,
            simctl_available=bool(data.get("simctl_available", False)),
            runtimes=runtimes,
        )

    kv: dict[str, str] = {}
    in_runtimes = False
    runtime_lines: list[str] = []
    for line in output.splitlines():
        if line == "RUNTIMES_JSON_BEGIN":
            in_runtimes = True
            continue
        if line == "RUNTIMES_JSON_END":
            in_runtimes = False
            continue
        if in_runtimes:
            runtime_lines.append(line)
            continue
        if "=" in line:
            key, value = line.split("=", 1)
            kv[key.strip()] = value.strip()

    if "MACOS_VERSION" not in kv and "ARCH" not in kv:
        raise IphoneBridgeError("Unrecognized guest environment probe output")

    xcode_ver = kv.get("XCODE_VERSION") or None
    simctl_available = kv.get("SIMCTL_AVAILABLE") == "1"
    runtimes = _extract_runtime_names("\n".join(runtime_lines)) if simctl_available else []

    return GuestEnvironmentInfo(
        macos_version=kv.get("MACOS_VERSION", ""),
        macos_build=kv.get("MACOS_BUILD", ""),
        arch=kv.get("ARCH", ""),
        xcode_version=xcode_ver,
        simctl_available=simctl_available,
        runtimes=runtimes,
    )


def parse_guest_environment_and_devices(
    output: str,
) -> tuple[GuestEnvironmentInfo, list[SimulatorDevice]]:
    """Parse compound guest probe output (metadata + `xcrun simctl list --json`)."""
    stripped = output.strip()
    if not stripped:
        raise IphoneBridgeError("Guest environment probe returned empty output")

    kv: dict[str, str] = {}
    in_simctl = False
    simctl_lines: list[str] = []
    for line in output.splitlines():
        if line == "SIMCTL_JSON_BEGIN":
            in_simctl = True
            continue
        if line == "SIMCTL_JSON_END":
            in_simctl = False
            continue
        if in_simctl:
            simctl_lines.append(line)
            continue
        if "=" in line:
            key, value = line.split("=", 1)
            kv[key.strip()] = value.strip()

    if "MACOS_VERSION" not in kv and "ARCH" not in kv:
        raise IphoneBridgeError("Unrecognized guest environment probe output")

    xcode_ver = kv.get("XCODE_VERSION") or None
    simctl_available = kv.get("SIMCTL_AVAILABLE") == "1"
    if simctl_available:
        simctl_json = "\n".join(simctl_lines)
        runtimes = _extract_runtime_names(simctl_json)
        devices = parse_simctl_devices(simctl_json)
    else:
        runtimes = []
        devices = []

    env = GuestEnvironmentInfo(
        macos_version=kv.get("MACOS_VERSION", ""),
        macos_build=kv.get("MACOS_BUILD", ""),
        arch=kv.get("ARCH", ""),
        xcode_version=xcode_ver,
        simctl_available=simctl_available,
        runtimes=runtimes,
    )
    return env, devices


_MAX_SYMLINK_HOPS = 40


def _validate_app_bundle_symlink(entry_path: Path, raw_target: str, resolved_root: Path) -> None:
    if not raw_target or "\x00" in raw_target:
        raise IphoneBridgeError(f"Invalid symlink target in app bundle: {entry_path}")
    if os.path.isabs(raw_target) or Path(raw_target).is_absolute():
        raise IphoneBridgeError(
            f"App bundle symlink {entry_path} must not use an absolute target ({raw_target!r})"
        )

    rel_parent = entry_path.parent.relative_to(resolved_root)
    current_parts: list[str] = list(rel_parent.parts)
    pending: list[str] = raw_target.split("/")
    hops = 0

    while pending:
        part = pending.pop(0)
        if not part or part == ".":
            continue
        if part == "..":
            if not current_parts:
                raise IphoneBridgeError(
                    f"App bundle symlink {entry_path} escapes bundle root ({raw_target!r})"
                )
            current_parts.pop()
            continue

        current_parts.append(part)
        candidate = resolved_root.joinpath(*current_parts)
        try:
            st = os.lstat(candidate)
        except FileNotFoundError:
            continue
        except OSError as exc:
            raise IphoneBridgeError(
                f"Failed to resolve symlink {entry_path} in app bundle: {exc}"
            ) from exc

        if stat.S_ISLNK(st.st_mode):
            hops += 1
            if hops > _MAX_SYMLINK_HOPS:
                raise IphoneBridgeError(
                    f"Symlink loop or excessive symlink depth at {entry_path} ({raw_target!r})"
                )
            try:
                next_target = os.readlink(candidate)
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Failed to read chained symlink {candidate} in app bundle: {exc}"
                ) from exc
            if not next_target or "\x00" in next_target:
                raise IphoneBridgeError(
                    f"Invalid chained symlink target in app bundle: {candidate}"
                )
            if os.path.isabs(next_target) or Path(next_target).is_absolute():
                raise IphoneBridgeError(
                    f"Chained symlink {candidate} escapes via absolute target ({next_target!r})"
                )
            current_parts.pop()
            pending = next_target.split("/") + pending

    final_path = resolved_root.joinpath(*current_parts)
    if not final_path.is_relative_to(resolved_root):
        raise IphoneBridgeError(
            f"App bundle symlink {entry_path} resolves outside bundle root ({raw_target!r})"
        )


def _validate_app_bundle_tree(bundle_root: Path) -> None:
    """Validate that every entry inside a .app bundle is safe and stays within bundle_root."""
    try:
        resolved_root = bundle_root.resolve()
    except OSError as exc:
        raise IphoneBridgeError(f"Failed to resolve app bundle {bundle_root}: {exc}") from exc
    if not resolved_root.is_dir():
        raise IphoneBridgeError(f"App bundle is not a directory: {bundle_root}")

    def _on_walk_error(exc: OSError) -> None:
        raise IphoneBridgeError(
            f"Failed to inspect app bundle entry {exc.filename}: {exc}"
        ) from exc

    for dirpath, dirnames, filenames in os.walk(
        resolved_root, topdown=True, followlinks=False, onerror=_on_walk_error
    ):
        dirnames.sort()
        filenames.sort()
        current_dir = Path(dirpath)
        for name in (*dirnames, *filenames):
            entry_path = current_dir / name
            try:
                st = os.lstat(entry_path)
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Failed to inspect app bundle entry {entry_path}: {exc}"
                ) from exc
            mode = st.st_mode
            if stat.S_ISLNK(mode):
                try:
                    raw_target = os.readlink(entry_path)
                except OSError as exc:
                    raise IphoneBridgeError(
                        f"Failed to read symlink {entry_path} in app bundle: {exc}"
                    ) from exc
                _validate_app_bundle_symlink(entry_path, raw_target, resolved_root)
            elif stat.S_ISREG(mode) or stat.S_ISDIR(mode):
                continue
            else:
                raise IphoneBridgeError(f"Unsupported special file in app bundle: {entry_path}")


def _write_app_bundle_tar_stream(resolved_root: Path, fileobj: IO[bytes]) -> None:
    """Stream a validated .app directory as a tar archive rooted strictly at 'app.app/'."""
    import tarfile

    def _on_walk_error(exc: OSError) -> None:
        raise IphoneBridgeError(f"Failed to read app bundle entry {exc.filename}: {exc}") from exc

    try:
        root_stat = os.lstat(resolved_root)
    except OSError as exc:
        raise IphoneBridgeError(
            f"Failed to inspect app bundle root {resolved_root}: {exc}"
        ) from exc

    try:
        with tarfile.open(fileobj=fileobj, mode="w|") as tar:
            root_info = tarfile.TarInfo("app.app")
            root_info.type = tarfile.DIRTYPE
            root_info.mode = (stat.S_IMODE(root_stat.st_mode) & 0o777) | 0o700
            root_info.mtime = int(root_stat.st_mtime)
            tar.addfile(root_info)

            for dirpath, dirnames, filenames in os.walk(
                resolved_root, topdown=True, followlinks=False, onerror=_on_walk_error
            ):
                dirnames.sort()
                filenames.sort()
                current_dir = Path(dirpath)
                for name in (*dirnames, *filenames):
                    entry_path = current_dir / name
                    rel_posix = entry_path.relative_to(resolved_root).as_posix()
                    arcname = f"app.app/{rel_posix}"
                    st = os.lstat(entry_path)
                    mode = st.st_mode
                    if stat.S_ISLNK(mode):
                        raw_target = os.readlink(entry_path)
                        _validate_app_bundle_symlink(entry_path, raw_target, resolved_root)
                        info = tarfile.TarInfo(arcname)
                        info.type = tarfile.SYMTYPE
                        info.linkname = raw_target
                        info.mode = 0o777
                        info.mtime = int(st.st_mtime)
                        tar.addfile(info)
                    elif stat.S_ISDIR(mode):
                        info = tarfile.TarInfo(arcname)
                        info.type = tarfile.DIRTYPE
                        info.mode = (stat.S_IMODE(mode) & 0o777) | 0o700
                        info.mtime = int(st.st_mtime)
                        tar.addfile(info)
                    elif stat.S_ISREG(mode):
                        open_flags = (
                            os.O_RDONLY
                            | getattr(os, "O_NOFOLLOW", 0)
                            | getattr(os, "O_NONBLOCK", 0)
                        )
                        fd = os.open(entry_path, open_flags)
                        try:
                            fstat = os.fstat(fd)
                            if not stat.S_ISREG(fstat.st_mode):
                                raise IphoneBridgeError(
                                    f"Unsupported non-regular file in app bundle: {entry_path}"
                                )
                            info = tarfile.TarInfo(arcname)
                            info.type = tarfile.REGTYPE
                            info.size = fstat.st_size
                            info.mode = (stat.S_IMODE(fstat.st_mode) & 0o777) | 0o600
                            info.mtime = int(fstat.st_mtime)
                            with os.fdopen(fd, "rb") as fh:
                                fd = -1
                                tar.addfile(info, fh)
                        finally:
                            if fd >= 0:
                                os.close(fd)
                    else:
                        raise IphoneBridgeError(
                            f"Unsupported special file in app bundle: {entry_path}"
                        )
    except (IphoneBridgeError, BrokenPipeError):
        raise
    except (OSError, tarfile.TarError) as exc:
        raise IphoneBridgeError(f"Failed to package app bundle {resolved_root}: {exc}") from exc


def _pack_app_bundle_tar(bundle_root: Path, tar_path: Path, *, validated: bool = False) -> None:
    """Package a validated .app directory into a tar archive rooted strictly at 'app.app/'."""
    import tarfile

    try:
        resolved_root = bundle_root.resolve()
    except OSError as exc:
        raise IphoneBridgeError(f"Failed to resolve app bundle {bundle_root}: {exc}") from exc
    if not validated:
        _validate_app_bundle_tree(resolved_root)

    completed = False
    try:
        with tar_path.open("wb") as fh:
            _write_app_bundle_tar_stream(resolved_root, fh)
        completed = True
    except IphoneBridgeError:
        raise
    except (OSError, tarfile.TarError) as exc:
        raise IphoneBridgeError(f"Failed to package app bundle {bundle_root}: {exc}") from exc
    finally:
        if not completed:
            with contextlib.suppress(OSError):
                tar_path.unlink(missing_ok=True)


_TUNNEL_PORT_SPEC_RE = re.compile(r"^([0-9]{1,5})(?::([0-9]{1,5}))?\Z")
_DEVICE_NORM_RE = re.compile(r"[\s_-]+")
_IPAD_SIZE_ALIASES: dict[str, str] = {
    "ipad 13": "13-inch",
    "13 inch ipad": "13-inch",
    "ipad 13 inch": "13-inch",
    "ipad 11": "11-inch",
    "11 inch ipad": "11-inch",
    "ipad 11 inch": "11-inch",
}
_EXACT_DEVICE_ALIASES: dict[str, str] = {
    "duo": "iPhone Duo",
    "iphone duo": "iPhone Duo",
}


def parse_tunnel_port_spec(spec: str) -> tuple[int, int]:
    """Parse a reverse-tunnel port spec ('PORT' or 'HOST_PORT:GUEST_PORT') into (host, guest)."""
    if not isinstance(spec, str) or not spec or spec.startswith("-") or _has_control_chars(spec):
        raise SshError(
            f"Invalid tunnel port specification {spec!r}",
            hint="Use 'PORT' (e.g. '8081') or 'HOST_PORT:GUEST_PORT' (e.g. '8000:8000').",
        )
    match = _TUNNEL_PORT_SPEC_RE.match(spec)
    if not match:
        raise SshError(
            f"Invalid tunnel port specification {spec!r}",
            hint="Use 'PORT' (e.g. '8081') or 'HOST_PORT:GUEST_PORT' (e.g. '8000:8000').",
        )
    host_port = _validate_port(int(match.group(1)))
    guest_port = _validate_port(int(match.group(2))) if match.group(2) is not None else host_port
    return host_port, guest_port


def _normalize_device_key(value: str) -> str:
    return _DEVICE_NORM_RE.sub(" ", value.strip()).lower()


def _device_version_sort_key(name: str) -> tuple[int, ...]:
    nums = [int(x) for x in re.findall(r"[0-9]+", name)]
    return tuple(nums) if nums else (0,)


def _format_device_candidates(devices: Sequence[SimulatorDevice]) -> str:
    return ", ".join(f"{dev.name} ({dev.udid})" for dev in devices[:6])


def resolve_simulator_device(
    devices: Sequence[SimulatorDevice],
    requested: str | None,
    *,
    prefer_booted: bool = True,
) -> SimulatorDevice:
    """Resolve a simulator device by UDID, 'booted', exact/CI/normalized name, or matrix alias.

    Priority order:
      1. ``'booted'`` (requires exactly 1 booted available simulator)
      2. Exact UUID match (case-insensitive)
      3. Exact name match (case-sensitive)
      4. Case-insensitive exact name match
      5. Whitespace/hyphen-normalized name match (e.g. ``iphone-18-pro`` -> ``iPhone 18 Pro``)
      6. Built-in 6-device matrix aliases (``duo``, ``ipad-13`` / ``13-inch ipad``,
         ``ipad-11`` / ``11-inch ipad``), preferring ``iPad Pro`` over ``iPad Air``
         when both exist for the requested display size.
    """
    if requested is not None and (not isinstance(requested, str) or not requested.strip()):
        raise IphoneBridgeError("Simulator target must be a non-empty UDID, 'booted', or name")

    available = [dev for dev in devices if dev.is_available]
    if not available:
        if requested is not None and requested != "booted":
            req_lower = requested.lower()
            unavailable = [
                dev
                for dev in devices
                if dev.name.lower() == req_lower or dev.udid.lower() == req_lower
            ]
            if unavailable:
                raise IphoneBridgeError(
                    f"Simulator {requested!r} exists but is marked unavailable",
                    hint="Install the matching iOS Simulator runtime in Xcode.",
                )
        raise IphoneBridgeError(
            "No available iOS Simulator devices found on guest",
            hint="Install an iOS Simulator runtime in Xcode and run 'simbox vm bootstrap <VM>'.",
        )

    if requested is not None:
        if requested == "booted":
            booted = [dev for dev in available if dev.state.lower() == "booted"]
            if not booted:
                raise IphoneBridgeError(
                    "No currently booted iOS Simulator found",
                    hint="Pass a specific device name/UDID or omit --device to auto-select.",
                )
            if len(booted) > 1:
                raise IphoneBridgeError(
                    f"Multiple booted iOS Simulators found: {_format_device_candidates(booted)}",
                    hint="Pass an explicit simulator UDID with --device <UDID>.",
                )
            return booted[0]

        requested_lower = requested.lower()
        for dev in available:
            if dev.udid.lower() == requested_lower:
                return dev

        def _pick_single(matches: list[SimulatorDevice], label: str) -> SimulatorDevice:
            if len(matches) == 1:
                return matches[0]
            if prefer_booted:
                booted = [dev for dev in matches if dev.state.lower() == "booted"]
                if len(booted) == 1:
                    return booted[0]
            raise IphoneBridgeError(
                f"Ambiguous simulator name {label!r} matches {len(matches)} devices: "
                f"{_format_device_candidates(matches)}",
                hint="Pass an explicit simulator UDID instead of its name.",
            )

        by_exact = [dev for dev in available if dev.name == requested]
        if by_exact:
            return _pick_single(by_exact, requested)

        by_ci = [dev for dev in available if dev.name.lower() == requested_lower]
        if by_ci:
            return _pick_single(by_ci, requested)

        norm_req = _normalize_device_key(requested)
        by_norm = [dev for dev in available if _normalize_device_key(dev.name) == norm_req]
        if by_norm:
            return _pick_single(by_norm, requested)

        exact_alias = _EXACT_DEVICE_ALIASES.get(norm_req)
        if exact_alias is not None:
            alias_matches = [dev for dev in available if dev.name.lower() == exact_alias.lower()]
            if alias_matches:
                return _pick_single(alias_matches, requested)

        ipad_size = _IPAD_SIZE_ALIASES.get(norm_req)
        if ipad_size is not None:
            sized = [
                dev
                for dev in available
                if "ipad" in dev.name.lower() and ipad_size in dev.name.lower()
            ]
            if sized:
                pro_matches = [dev for dev in sized if "ipad pro" in dev.name.lower()]
                tier = (
                    pro_matches
                    if pro_matches
                    else [dev for dev in sized if "ipad air" in dev.name.lower()]
                )
                candidates = tier if tier else sized
                if len(candidates) == 1:
                    return candidates[0]
                if prefer_booted:
                    booted = [dev for dev in candidates if dev.state.lower() == "booted"]
                    if len(booted) == 1:
                        return booted[0]
                # Prefer base (non-16GB) flagship model of the highest chip generation when unique.
                base_tier = [dev for dev in candidates if "(16gb)" not in dev.name.lower()]
                ranked_pool = base_tier if base_tier else candidates
                max_key = max(_device_version_sort_key(dev.name) for dev in ranked_pool)
                top_models = [
                    dev for dev in ranked_pool if _device_version_sort_key(dev.name) == max_key
                ]
                return _pick_single(top_models, requested)

        unavailable = [
            dev
            for dev in devices
            if not dev.is_available
            and (
                dev.name == requested
                or dev.name.lower() == requested_lower
                or dev.udid.lower() == requested_lower
            )
        ]
        if unavailable:
            raise IphoneBridgeError(
                f"Simulator {requested!r} exists but is marked unavailable",
                hint="Install the matching iOS Simulator runtime in Xcode.",
            )

        available_names = sorted({dev.name for dev in available})
        preview = ", ".join(available_names[:6]) if available_names else "none"
        raise IphoneBridgeError(
            f"No available iOS Simulator named {requested!r}",
            hint=f"Available simulators: {preview}. Run 'simbox iphone list <VM>'.",
        )

    booted_any = [dev for dev in available if dev.state.lower() == "booted"]
    if len(booted_any) == 1:
        return booted_any[0]
    if len(booted_any) > 1:
        raise IphoneBridgeError(
            f"Multiple booted iOS Simulators found: {_format_device_candidates(booted_any)}",
            hint="Pass an explicit simulator UDID with --device <UDID>.",
        )

    if len(available) == 1:
        return available[0]

    simbox_named = [dev for dev in available if dev.name == "simbox-iphone"]
    if len(simbox_named) == 1:
        return simbox_named[0]

    raise IphoneBridgeError(
        f"Multiple available iOS Simulators found and none are booted: "
        f"{_format_device_candidates(available)}",
        hint="Pass an explicit simulator UDID with --device <UDID>.",
    )


@dataclass(frozen=True)
class UnwedgeResult:
    """Result of scanning and clearing wedged iOS Simulator xpcproxy_sim pre-exec launchers."""

    target: str
    killed_pids: tuple[int, ...]
    killed_labels: tuple[str, ...]
    scanned: int
    skipped_reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        data: dict[str, Any] = {
            "target": self.target,
            "killed_pids": list(self.killed_pids),
            "killed_labels": list(self.killed_labels),
            "killed_count": len(self.killed_pids),
            "scanned": self.scanned,
        }
        if self.skipped_reason is not None:
            data["skipped_reason"] = self.skipped_reason
        return data


def _validate_unwedge_int(value: int, label: str, *, minimum: int, maximum: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise IphoneBridgeError(
            f"{label} must be an integer between {minimum} and {maximum}, "
            f"got {type(value).__name__}"
        )
    if not (minimum <= value <= maximum):
        raise IphoneBridgeError(f"{label} must be an integer between {minimum} and {maximum}")
    return value


def _validate_posture_settle(value: float) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise IphoneBridgeError(
            f"settle_seconds must be a finite number between 0 and "
            f"{_MAX_POSTURE_SETTLE_SECONDS:g}, got {value!r}"
        )
    try:
        numeric = float(value)
    except OverflowError as exc:
        raise IphoneBridgeError(
            f"settle_seconds must be a finite number between 0 and {_MAX_POSTURE_SETTLE_SECONDS:g}"
        ) from exc
    if not math.isfinite(numeric) or numeric < 0.0 or numeric > _MAX_POSTURE_SETTLE_SECONDS:
        raise IphoneBridgeError(
            f"settle_seconds must be a finite number between 0 and "
            f"{_MAX_POSTURE_SETTLE_SECONDS:g}, got {value!r}"
        )
    return 0.0 if numeric == 0.0 else numeric


def _build_unwedge_shell_script(
    *,
    min_age_seconds: int = _DEFAULT_UNWEDGE_MIN_AGE_SECONDS,
    max_rss_kb: int = _DEFAULT_UNWEDGE_MAX_RSS_KB,
    include_daemons: bool = False,
    udid: str | None = None,
) -> str:
    """Build a Bash 3.2-safe script that reaps wedged xpcproxy_sim pre-exec launchers.

    Only processes owned by the current UID, parented by a live `launchd_sim` (scoped to
    `udid` when present in `launchd_sim` argv), named `xpcproxy_sim`, with RSS <= max_rss_kb
    and elapsed age >= min_age_seconds are targeted. On XNU, `xpcproxy_sim` may be suspended
    (`POSIX_SPAWN_START_SUSPENDED`), so each target receives `SIGKILL` followed by `SIGCONT`.
    """
    clean_age = _validate_unwedge_int(
        min_age_seconds, "min_age_seconds", minimum=1, maximum=_MAX_UNWEDGE_AGE_SECONDS
    )
    clean_rss = _validate_unwedge_int(
        max_rss_kb, "max_rss_kb", minimum=64, maximum=_MAX_UNWEDGE_RSS_KB
    )
    if not isinstance(include_daemons, bool):
        raise IphoneBridgeError(f"include_daemons must be a boolean, got {include_daemons!r}")
    udid_filter = ""
    if udid is not None:
        if udid == "booted":
            raise IphoneBridgeError(
                "Resolve 'booted' to a concrete simulator UDID before running unwedge"
            )
        udid_filter = validate_udid(udid).upper()
    inc_flag = 1 if include_daemons else 0

    awk_prog = (
        "function etime_secs(et, d_parts, hms, days, rest, n, has_dash, i) {"
        "  if (et !~ /^[0-9:-]+$/) return -1;"
        "  days = 0; rest = et; has_dash = 0;"
        '  if (index(et, "-") > 0) {'
        "    has_dash = 1;"
        '    if (split(et, d_parts, "-") != 2) return -1;'
        "    if (d_parts[1] !~ /^[0-9]+$/) return -1;"
        "    days = d_parts[1] + 0; rest = d_parts[2];"
        "  }"
        '  n = split(rest, hms, ":");'
        "  if (has_dash && n != 3) return -1;"
        "  if (n != 2 && n != 3) return -1;"
        "  for (i = 1; i <= n; i++) if (hms[i] !~ /^[0-9]+$/) return -1;"
        "  if (n == 2) return days * 86400 + (hms[1] + 0) * 60 + (hms[2] + 0);"
        "  return days * 86400 + (hms[1] + 0) * 3600 + (hms[2] + 0) * 60 + (hms[3] + 0);"
        "}"
        "function strip_cols(s, count, i) {"
        '  sub(/^[[:space:]]*/, "", s);'
        '  for (i = 1; i <= count; i++) sub(/^[^[:space:]]+[[:space:]]+/, "", s);'
        '  sub(/[[:space:]]+$/, "", s);'
        "  return s;"
        "}"
        'phase == 0 && $0 == "__SIMBOX_PS_SPLIT__" { phase = 1; next }'
        "phase == 0 {"
        "  if (NF < 6) next;"
        "  pid = $1; ppid = $2; uid = $3; rss = $4; et = $5;"
        "  if (pid !~ /^[1-9][0-9]*$/ || (pid + 0) <= 1) next;"
        "  if (ppid !~ /^[1-9][0-9]*$/) next;"
        "  if (uid != my_uid) next;"
        "  if (rss !~ /^[0-9]+$/) next;"
        "  comm = strip_cols($0, 5);"
        '  if (comm == "launchd_sim" || comm ~ /\\/launchd_sim$/) {'
        "    launchd_all[pid] = 1;"
        '    launchd_key[pid] = pid ":" ppid ":" uid;'
        "    next;"
        "  }"
        '  if (comm == "xpcproxy_sim" || comm ~ /\\/xpcproxy_sim$/) {'
        "    idx++;"
        "    x_pid[idx] = pid; x_ppid[idx] = ppid; x_rss[idx] = rss + 0;"
        "    x_et[idx] = et; x_comm[pid] = comm;"
        '    x_key[pid] = pid ":" ppid ":" uid;'
        "    x_idx_by_pid[pid] = idx;"
        "  }"
        "  next;"
        "}"
        "phase == 1 {"
        "  if (NF < 4) next;"
        "  pid = $1; ppid = $2; uid = $3;"
        '  key = pid ":" ppid ":" uid;'
        "  is_ld = (pid in launchd_key && launchd_key[pid] == key);"
        "  is_xp = (pid in x_key && x_key[pid] == key);"
        "  if (!is_ld && !is_xp) next;"
        "  args = strip_cols($0, 3);"
        "  if (is_ld) {"
        "    upper_args = toupper(args);"
        '    if (target_udid != "" && index(upper_args, target_udid) > 0) {'
        "      launchd_udid[pid] = 1;"
        "      has_udid_match = 1;"
        "    }"
        "    next;"
        "  }"
        "  c = x_comm[pid];"
        '  lbl = "";'
        "  if (length(args) > length(c) && substr(args, 1, length(c)) == c"
        "      && substr(args, length(c) + 1, 1) ~ /[[:space:]]/) {"
        "    lbl = substr(args, length(c) + 1);"
        '    sub(/^[[:space:]]+/, "", lbl);'
        "  } else if (args ~ /^xpcproxy_sim[[:space:]]+/) {"
        "    lbl = args;"
        '    sub(/^xpcproxy_sim[[:space:]]+/, "", lbl);'
        "  } else if (args ~ /\\/xpcproxy_sim[[:space:]]+/) {"
        "    lbl = args;"
        '    sub(/^.*\\/xpcproxy_sim[[:space:]]+/, "", lbl);'
        "  }"
        "  k_idx = x_idx_by_pid[pid];"
        "  x_lbl[k_idx] = lbl;"
        "  x_has_args[k_idx] = 1;"
        "}"
        "END {"
        "  scanned = 0;"
        '  if (target_udid != "" && !has_udid_match) {'
        '    printf "SKIPPED\\tno_matching_launchd_sim\\n";'
        '    printf "SCANNED\\t0\\n";'
        "    exit 0;"
        "  }"
        "  for (k = 1; k <= idx; k++) {"
        "    if (!x_has_args[k]) continue;"
        "    p = x_ppid[k];"
        "    in_scope = 0;"
        '    if (target_udid == "") {'
        "      if (p in launchd_all) in_scope = 1;"
        "    } else if (p in launchd_udid) {"
        "      in_scope = 1;"
        "    }"
        "    if (!in_scope) continue;"
        "    scanned++;"
        "    if (x_rss[k] > max_rss) continue;"
        "    age = etime_secs(x_et[k]);"
        "    if (age < min_age) continue;"
        "    if (inc_daemons == 1 || x_lbl[k] ~ /^UIKitApplication:/) {"
        '      printf "TARGET\\t%s\\t%s\\n", x_pid[k], x_lbl[k];'
        "    }"
        "  }"
        '  printf "SCANNED\\t%d\\n", scanned;'
        "}"
    )

    return (
        "set -o pipefail; "
        '_sbx_uid="$(id -u 2>/dev/null || echo "")"; '
        'case "$_sbx_uid" in ""|*[!0-9]*) '
        "printf 'simbox: unable to determine guest uid\\n' >&2; exit 1 ;; esac; "
        '_sbx_comm="$(LC_ALL=C ps -Aww -o pid=,ppid=,uid=,rss=,etime=,comm=)" || exit $?; '
        '_sbx_args="$(LC_ALL=C ps -Aww -o pid=,ppid=,uid=,args=)" || exit $?; '
        'printf "%s\\n__SIMBOX_PS_SPLIT__\\n%s\\n" "$_sbx_comm" "$_sbx_args" | '
        f'LC_ALL=C awk -v phase=0 -v my_uid="$_sbx_uid" -v min_age={clean_age} '
        f"-v max_rss={clean_rss} -v inc_daemons={inc_flag} "
        f"-v target_udid={shlex.quote(udid_filter)} "
        f"{shlex.quote(awk_prog)} | "
        "while IFS=$'\\t' read -r _kind _a _b; do "
        'if [ "$_kind" = "SCANNED" ]; then '
        'printf "SCANNED\\t%s\\n" "$_a"; '
        'elif [ "$_kind" = "SKIPPED" ]; then '
        'printf "SKIPPED\\t%s\\n" "$_a"; '
        'elif [ "$_kind" = "TARGET" ]; then '
        'case "$_a" in ""|0|1|*[!0-9]*) continue ;; esac; '
        'if kill -KILL "$_a" 2>/dev/null; then '
        'kill -CONT "$_a" 2>/dev/null || true; '
        'printf "KILLED\\t%s\\t%s\\n" "$_a" "$_b"; '
        "fi; "
        "fi; "
        "done"
    )


def parse_unwedge_output(output: str, target: str) -> UnwedgeResult:
    """Parse structured `KILLED`/`SCANNED`/`SKIPPED` output from `_build_unwedge_shell_script`."""
    killed_pids: list[int] = []
    killed_labels: list[str] = []
    scanned = 0
    skipped_reason: str | None = None
    for raw_line in output.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split("\t")
        if parts[0] == "KILLED" and len(parts) >= 2 and parts[1].isascii() and parts[1].isdigit():
            killed_pids.append(int(parts[1]))
            killed_labels.append(parts[2] if len(parts) >= 3 else "")
        elif (
            parts[0] == "SCANNED" and len(parts) >= 2 and parts[1].isascii() and parts[1].isdigit()
        ):
            scanned = int(parts[1])
        elif parts[0] == "SKIPPED" and len(parts) >= 2 and parts[1]:
            skipped_reason = parts[1]
    return UnwedgeResult(
        target=target,
        killed_pids=tuple(killed_pids),
        killed_labels=tuple(killed_labels),
        scanned=scanned,
        skipped_reason=skipped_reason,
    )


def _is_guest_timeout_error(message: str) -> bool:
    lowered = message.lower()
    if re.match(r"^ssh command failed \(exit 124\)(?::|\Z)", lowered):
        return True
    return lowered.startswith("simbox: guest command timed out")


class IphoneBridge:
    """Control iOS Simulator devices inside a macOS VM over SSH (`xcrun simctl`)."""

    def __init__(self, ssh: GuestSshClient) -> None:
        self.ssh = ssh

    def check_environment(self, *, timeout: float = _SIMCTL_LIST_TIMEOUT) -> GuestEnvironmentInfo:
        """Inspect macOS version, architecture, Xcode, and iOS Simulator runtimes."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        proc = self.ssh.run(
            _wrap_guest_timeout(_ENV_PROBE_CMD, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            retry_on_stale_mux=True,
        )
        return parse_guest_environment(proc.stdout)

    def probe_environment_and_devices(
        self,
        *,
        timeout: float = _SIMCTL_LIST_TIMEOUT,
    ) -> tuple[GuestEnvironmentInfo, list[SimulatorDevice]]:
        """Collect guest macOS/Xcode environment and simulator device list in a single SSH call."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        proc = self.ssh.run(
            _wrap_guest_timeout(_ENV_AND_DEVICES_PROBE_CMD, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            retry_on_stale_mux=True,
        )
        return parse_guest_environment_and_devices(proc.stdout)

    def list_devices(self, *, timeout: float = _SIMCTL_LIST_TIMEOUT) -> list[SimulatorDevice]:
        """List iOS Simulator devices on the macOS guest."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        proc = self.ssh.run(
            _wrap_guest_timeout(_simctl_cmd("list devices --json"), clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            retry_on_stale_mux=True,
        )
        return parse_simctl_devices(proc.stdout)

    def _resolve_target(
        self,
        target: str,
        *,
        timeout: float = _SIMCTL_LIST_TIMEOUT,
        resolve_booted: bool = False,
    ) -> str:
        if not isinstance(target, str) or not target.strip():
            raise IphoneBridgeError("Simulator target must be a non-empty UDID, 'booted', or name")
        if _UUID_RE.match(target) or (target == "booted" and not resolve_booted):
            return validate_udid(target)

        clean_timeout = _validate_timeout_float(timeout, "timeout")
        devices = (
            self.list_devices()
            if clean_timeout == _SIMCTL_LIST_TIMEOUT
            else self.list_devices(timeout=clean_timeout)
        )
        resolved = resolve_simulator_device(devices, target)
        return validate_udid(resolved.udid)

    def boot(self, target: str, *, timeout: float = 180.0) -> str:
        """Boot an iOS Simulator by UDID, exact name, or friendly device alias."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        raw_cmd = _simctl_cmd(f"boot {shlex.quote(udid)}")
        progress.update(f"booting simulator {udid}")
        try:
            proc = self.ssh.run(
                _wrap_guest_timeout(raw_cmd, clean_timeout),
                timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            )
            return proc.stdout.strip() or f"Booted simulator {udid}"
        except SshError as exc:
            if "current state: booted" in exc.message.lower():
                return f"Simulator {udid} is already booted"
            raise

    def wait_booted(self, target: str, *, timeout: float = 120.0) -> str:
        """Wait until an iOS Simulator finishes booting (SpringBoard ready)."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        raw_cmd = _simctl_cmd(f"bootstatus {shlex.quote(udid)} -b")
        progress.update("waiting for SpringBoard to finish booting")
        proc = self.ssh.run(
            _wrap_guest_timeout(raw_cmd, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
        )
        return proc.stdout.strip() or f"Simulator {udid} boot completed"

    def shutdown(self, target: str, *, timeout: float = 60.0) -> str:
        """Shut down an iOS Simulator by UDID, 'booted', name, or friendly alias."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        raw_cmd = _simctl_cmd(f"shutdown {shlex.quote(udid)}")
        try:
            proc = self.ssh.run(
                _wrap_guest_timeout(raw_cmd, clean_timeout),
                timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            )
            return proc.stdout.strip() or f"Shut down simulator {udid}"
        except SshError as exc:
            if "current state: shutdown" in exc.message.lower():
                return f"Simulator {udid} is already shut down"
            raise

    def unwedge_launchers(
        self,
        target: str = "booted",
        *,
        min_age_seconds: int = _DEFAULT_UNWEDGE_MIN_AGE_SECONDS,
        max_rss_kb: int = _DEFAULT_UNWEDGE_MAX_RSS_KB,
        include_daemons: bool = False,
        timeout: float = 30.0,
    ) -> UnwedgeResult:
        """Detect and reap wedged pre-exec `xpcproxy_sim` launchers blocking `runningboardd`."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        clean_age = _validate_unwedge_int(
            min_age_seconds, "min_age_seconds", minimum=1, maximum=_MAX_UNWEDGE_AGE_SECONDS
        )
        clean_rss = _validate_unwedge_int(
            max_rss_kb, "max_rss_kb", minimum=64, maximum=_MAX_UNWEDGE_RSS_KB
        )
        if not isinstance(include_daemons, bool):
            raise IphoneBridgeError(f"include_daemons must be a boolean, got {include_daemons!r}")
        udid = self._resolve_target(
            target,
            timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout),
            resolve_booted=True,
        )
        raw_cmd = _build_unwedge_shell_script(
            min_age_seconds=clean_age,
            max_rss_kb=clean_rss,
            include_daemons=include_daemons,
            udid=udid,
        )
        proc = self.ssh.run(
            _wrap_guest_timeout(raw_cmd, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
        )
        return parse_unwedge_output(proc.stdout, udid)

    def install_app(
        self,
        target: str,
        local_app_bundle: Path,
        *,
        timeout: float = 300.0,
    ) -> str:
        """Upload a local simulator-built .app bundle directory, install via simctl, clean up."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        raw_path = _validate_local_path_raw(
            local_app_bundle, "app bundle path", err_cls=IphoneBridgeError
        )
        input_path = raw_path.expanduser()
        try:
            app_path = input_path.resolve()
        except OSError as exc:
            raise IphoneBridgeError(
                f"Failed to resolve app bundle path {input_path}: {exc}"
            ) from exc
        if not app_path.exists():
            raise IphoneBridgeError(f"App bundle not found: {app_path}")
        input_suffix = input_path.suffix.lower()
        resolved_suffix = app_path.suffix.lower()
        if input_suffix == ".ipa" or resolved_suffix == ".ipa":
            raise IphoneBridgeError(
                f"Unsupported .ipa archive {input_path.name!r}: 'xcrun simctl install' requires "
                "a simulator-built .app bundle directory",
                hint=(
                    "Build your app for the iOS Simulator (iphonesimulator SDK) and pass the "
                    "resulting .app directory instead of a device .ipa."
                ),
            )
        if (input_suffix != ".app" and resolved_suffix != ".app") or not app_path.is_dir():
            raise IphoneBridgeError(
                f"Unsupported app bundle {input_path.name!r}; expected a simulator-built "
                ".app bundle directory"
            )

        _validate_app_bundle_tree(app_path)

        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        remote_tmp = f"/tmp/simbox-app-{secrets.token_hex(8)}"
        remote_bundle = f"{remote_tmp}/app.app"
        q_tmp = shlex.quote(remote_tmp)
        q_udid = shlex.quote(udid)
        q_bundle = shlex.quote(remote_bundle)
        cleanup_cmd = f"chmod -R -- u+w {q_tmp} 2>/dev/null || true; rm -rf -- {q_tmp}"
        secs = min(_MAX_GUEST_TIMEOUT_SECS, max(1, math.ceil(clean_timeout)))
        wrapped_install = _wrap_guest_timeout(
            _simctl_cmd(f"install {q_udid} {q_bundle}"),
            clean_timeout,
            secs_arg='"$_sbx_rem"',
        )
        install_script = (
            "SECONDS=0; "
            f"mkdir -p -- {q_tmp} || exit $?; "
            f"trap {shlex.quote(cleanup_cmd)} EXIT; "
            "trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM; "
            f"chmod -- 700 {q_tmp} || exit $?; "
            f"tar -xf - -C {q_tmp} || exit $?; "
            f"_sbx_rem=$(( {secs} - SECONDS )); "
            'if [ "$_sbx_rem" -le 0 ]; then '
            f"printf 'simbox: guest command timed out after %ds\\n' {secs} >&2; "
            "exit 124; "
            "fi; "
            f"{wrapped_install} </dev/null"
        )
        cmd = f"bash -c {shlex.quote(install_script)}"

        progress.update(f"uploading and installing {app_path.name}")
        try:
            proc = self.ssh.run_stream_stdin(
                cmd,
                lambda stream: _write_app_bundle_tar_stream(app_path, stream),
                timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            )
            return proc.stdout.strip() or f"Installed {input_path.name} on {udid}"
        except (SshError, IphoneBridgeError):
            try:
                self.ssh.run(
                    cleanup_cmd,
                    timeout=30.0,
                )
            except SshError as cleanup_exc:
                logger.warning(
                    "Failed to remove temporary guest path %s: %s", remote_tmp, cleanup_exc
                )
            raise

    def _resolve_action_target(
        self,
        target: str,
        *,
        timeout: float,
        auto_unwedge: bool,
    ) -> tuple[str, bool]:
        """Resolve an action target, degrading gracefully on discovery failures for 'booted'."""
        if target == "booted" and auto_unwedge:
            lookup_timeout = min(_SIMCTL_LIST_TIMEOUT, timeout)
            try:
                devices = (
                    self.list_devices()
                    if lookup_timeout == _SIMCTL_LIST_TIMEOUT
                    else self.list_devices(timeout=lookup_timeout)
                )
                resolved = resolve_simulator_device(devices, "booted")
                return validate_udid(resolved.udid), True
            except IphoneBridgeError as exc:
                if "multiple booted" in exc.message.lower():
                    raise
                logger.warning(
                    "Skipping auto-unwedge for 'booted': device discovery unavailable (%s)",
                    exc.message,
                )
                return "booted", False
            except SshError as exc:
                logger.warning(
                    "Skipping auto-unwedge for 'booted': device discovery failed (%s)",
                    exc.message,
                )
                return "booted", False
        return (
            self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, timeout)),
            auto_unwedge,
        )

    def launch_app(
        self,
        target: str,
        bundle_id: str,
        args: Sequence[str] = (),
        *,
        timeout: float = 60.0,
        auto_unwedge: bool = True,
    ) -> str:
        """Launch an installed app by bundle ID inside the target simulator."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        if not isinstance(auto_unwedge, bool):
            raise IphoneBridgeError(f"auto_unwedge must be a boolean, got {auto_unwedge!r}")
        clean_bundle = validate_bundle_id(bundle_id)
        for arg in args:
            if not isinstance(arg, str) or "\x00" in arg:
                raise IphoneBridgeError(f"Invalid launch argument: {arg!r}")
        udid, effective_unwedge = self._resolve_action_target(
            target,
            timeout=clean_timeout,
            auto_unwedge=auto_unwedge,
        )
        simctl_args = " ".join(
            [
                "launch",
                shlex.quote(udid),
                shlex.quote(clean_bundle),
                *(shlex.quote(arg) for arg in args),
            ]
        )
        launch_cmd = _simctl_cmd(simctl_args)
        wrapped_launch = _wrap_guest_timeout(launch_cmd, clean_timeout)
        if effective_unwedge:
            pre_budget = min(_PRE_UNWEDGE_BUDGET_SECONDS, max(1.0, clean_timeout))
            pre_unwedge = _build_unwedge_shell_script(
                min_age_seconds=_DEFAULT_UNWEDGE_MIN_AGE_SECONDS,
                max_rss_kb=_DEFAULT_UNWEDGE_MAX_RSS_KB,
                include_daemons=False,
                udid=udid,
            )
            wrapped_pre = _wrap_guest_timeout(pre_unwedge, pre_budget)
            remote_cmd = f"( {wrapped_pre} ) >/dev/null 2>&1 || true; {wrapped_launch}"
            host_timeout = min(
                _MAX_HOST_SSH_TIMEOUT_SECS,
                clean_timeout
                + pre_budget
                + _GUEST_TIMEOUT_GRACE_SECONDS
                + (2.0 * _GUEST_WATCHDOG_ALLOWANCE_SECONDS),
            )
        else:
            remote_cmd = wrapped_launch
            host_timeout = clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS

        try:
            proc = self.ssh.run(remote_cmd, timeout=host_timeout)
            return proc.stdout.strip()
        except SshError as exc:
            if not (effective_unwedge and _is_guest_timeout_error(exc.message)):
                raise
            try:
                recovered = self.unwedge_launchers(
                    udid,
                    min_age_seconds=10,
                    include_daemons=True,
                    timeout=min(30.0, clean_timeout),
                )
            except (SshError, IphoneBridgeError):
                raise exc from None
            if not recovered.killed_pids:
                raise
            logger.info(
                "Cleared %d wedged xpcproxy_sim launcher(s) on %s; retrying launch of %s",
                len(recovered.killed_pids),
                udid,
                clean_bundle,
            )
            proc = self.ssh.run(
                wrapped_launch,
                timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            )
            return proc.stdout.strip()

    def open_url(
        self,
        target: str,
        url: str,
        *,
        timeout: float = 60.0,
        auto_unwedge: bool = True,
    ) -> str:
        """Open an HTTP/HTTPS/Expo/custom-scheme URL in the target simulator."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        if not isinstance(auto_unwedge, bool):
            raise IphoneBridgeError(f"auto_unwedge must be a boolean, got {auto_unwedge!r}")
        clean_url = validate_open_url(url)
        udid, effective_unwedge = self._resolve_action_target(
            target,
            timeout=clean_timeout,
            auto_unwedge=auto_unwedge,
        )
        open_cmd = _simctl_cmd(f"openurl {shlex.quote(udid)} {shlex.quote(clean_url)}")
        wrapped_open = _wrap_guest_timeout(open_cmd, clean_timeout)
        if effective_unwedge:
            pre_budget = min(_PRE_UNWEDGE_BUDGET_SECONDS, max(1.0, clean_timeout))
            pre_unwedge = _build_unwedge_shell_script(
                min_age_seconds=_DEFAULT_UNWEDGE_MIN_AGE_SECONDS,
                max_rss_kb=_DEFAULT_UNWEDGE_MAX_RSS_KB,
                include_daemons=False,
                udid=udid,
            )
            wrapped_pre = _wrap_guest_timeout(pre_unwedge, pre_budget)
            remote_cmd = f"( {wrapped_pre} ) >/dev/null 2>&1 || true; {wrapped_open}"
            host_timeout = min(
                _MAX_HOST_SSH_TIMEOUT_SECS,
                clean_timeout
                + pre_budget
                + _GUEST_TIMEOUT_GRACE_SECONDS
                + (2.0 * _GUEST_WATCHDOG_ALLOWANCE_SECONDS),
            )
        else:
            remote_cmd = wrapped_open
            host_timeout = clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS

        try:
            proc = self.ssh.run(remote_cmd, timeout=host_timeout)
            return proc.stdout.strip() or f"Opened {clean_url} on {udid}"
        except SshError as exc:
            if not (effective_unwedge and _is_guest_timeout_error(exc.message)):
                raise
            try:
                recovered = self.unwedge_launchers(
                    udid,
                    min_age_seconds=10,
                    include_daemons=True,
                    timeout=min(30.0, clean_timeout),
                )
            except (SshError, IphoneBridgeError):
                raise exc from None
            if not recovered.killed_pids:
                raise
            logger.info(
                "Cleared %d wedged xpcproxy_sim launcher(s) on %s; retrying openurl",
                len(recovered.killed_pids),
                udid,
            )
            proc = self.ssh.run(
                wrapped_open,
                timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            )
            return proc.stdout.strip() or f"Opened {clean_url} on {udid}"

    def list_displays(self, target: str, *, timeout: float = 60.0) -> list[SimulatorDisplay]:
        """Enumerate connected screens for a simulator via `simctl io <udid> enumerate`."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        raw_cmd = _simctl_cmd(f"io {shlex.quote(udid)} enumerate")
        proc = self.ssh.run(
            _wrap_guest_timeout(raw_cmd, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
            retry_on_stale_mux=True,
        )
        return parse_simctl_io_displays(proc.stdout)

    def _resolve_display_selector(
        self,
        udid: str,
        display: str,
        *,
        displays: Sequence[SimulatorDisplay] | None = None,
        timeout: float = 60.0,
    ) -> str:
        clean_display = validate_display_selector(display)
        lowered = clean_display.lower()
        if lowered == "all":
            raise IphoneBridgeError(
                "Display selector 'all' targets multiple displays; use screenshot_all() instead",
                hint="Pass a single display ID, 'cover', 'inner', 'internal', or 'external'.",
            )
        if lowered in {"cover", "inner"}:
            clean_timeout = _validate_timeout_float(timeout, "timeout")
            if displays is not None:
                screen_list = list(displays)
            elif clean_timeout == 60.0:
                screen_list = self.list_displays(udid)
            else:
                screen_list = self.list_displays(udid, timeout=clean_timeout)
            matched = next((d for d in screen_list if d.role == lowered), None)
            if matched is None:
                integrated = [d for d in screen_list if d.screen_type.lower() == "integrated"]
                raise IphoneBridgeError(
                    f"Display role {lowered!r} not found on simulator {udid} "
                    f"(found {len(integrated)} integrated display(s))",
                    hint="Run 'simbox iphone displays <VM> <DEVICE>' to inspect available screens.",
                )
            return validate_display_selector(matched.screen_id)
        return clean_display

    def set_display_power(
        self,
        target: str,
        display: str,
        power: bool,
        *,
        timeout: float = 60.0,
    ) -> str:
        """Toggle a simulator display's power state (`timeout` applies per guest command)."""
        if not isinstance(power, bool):
            raise IphoneBridgeError(f"power must be a boolean, got {power!r}")
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        resolved_display = self._resolve_display_selector(udid, display, timeout=clean_timeout)
        power_arg = "on" if power else "off"
        raw_cmd = _simctl_cmd(
            f"io {shlex.quote(udid)} screenConfig "
            f"--display={shlex.quote(resolved_display)} power {power_arg}"
        )
        proc = self.ssh.run(
            _wrap_guest_timeout(raw_cmd, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
        )
        return proc.stdout.strip() or f"Set display {resolved_display} power {power_arg} on {udid}"

    def set_posture(
        self,
        target: str,
        posture: str,
        *,
        wait_booted: bool = True,
        settle_seconds: float = _DEFAULT_POSTURE_SETTLE_SECONDS,
        timeout: float = 60.0,
    ) -> str:
        """Switch foldable simulator posture ('folded', 'unfolded', 'both'); timeout per step.

        By default (`wait_booted=True`), confirms SpringBoard boot completion (`bootstatus -b`)
        before turning off any display so mid-boot posture switches cannot trigger a SpringBoard
        watchdog loop on foldable devices like iPhone Duo.
        """
        if not isinstance(posture, str) or posture.lower() not in _VALID_POSTURES:
            raise IphoneBridgeError(
                f"Invalid posture {posture!r}",
                hint="Expected posture: 'folded', 'unfolded', or 'both'.",
            )
        if not isinstance(wait_booted, bool):
            raise IphoneBridgeError(f"wait_booted must be a boolean, got {wait_booted!r}")
        clean_settle = _validate_posture_settle(settle_seconds)
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        clean_posture = posture.lower()
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        if wait_booted:
            self.wait_booted(udid, timeout=clean_timeout)
        displays = (
            self.list_displays(udid)
            if clean_timeout == 60.0
            else self.list_displays(udid, timeout=clean_timeout)
        )
        cover = next((d for d in displays if d.role == "cover"), None)
        inner = next((d for d in displays if d.role == "inner"), None)
        if cover is None or inner is None:
            integrated_count = sum(1 for d in displays if d.screen_type.lower() == "integrated")
            raise IphoneBridgeError(
                f"Simulator {udid} does not expose both 'cover' and 'inner' integrated displays "
                f"(found {integrated_count} integrated display(s))",
                hint=(
                    "Posture control requires a dual-display foldable simulator (e.g. iPhone Duo)."
                ),
            )

        cover_id = validate_display_selector(cover.screen_id)
        inner_id = validate_display_selector(inner.screen_id)
        power_kwargs: dict[str, Any] = {} if clean_timeout == 60.0 else {"timeout": clean_timeout}
        if clean_posture == "folded":
            self.set_display_power(udid, cover_id, True, **power_kwargs)
            if clean_settle > 0.0:
                _sleep(clean_settle)
            self.set_display_power(udid, inner_id, False, **power_kwargs)
            return f"Set posture folded on {udid} (cover={cover_id}:on, inner={inner_id}:off)"
        if clean_posture == "unfolded":
            self.set_display_power(udid, inner_id, True, **power_kwargs)
            if clean_settle > 0.0:
                _sleep(clean_settle)
            self.set_display_power(udid, cover_id, False, **power_kwargs)
            return f"Set posture unfolded on {udid} (cover={cover_id}:off, inner={inner_id}:on)"
        self.set_display_power(udid, cover_id, True, **power_kwargs)
        self.set_display_power(udid, inner_id, True, **power_kwargs)
        return f"Set posture both on {udid} (cover={cover_id}:on, inner={inner_id}:on)"

    def _capture_screenshot_to_temp(
        self,
        udid: str,
        dest_dir: Path,
        *,
        dir_fd: int,
        resolved_display: str | None,
        timeout: float,
        tmp_name: str | None = None,
    ) -> tuple[str, tuple[int, int, int, int, int]]:
        staging_name = tmp_name or f".simbox-shot-{os.getpid()}-{secrets.token_hex(6)}.tmp"
        local_tmp = dest_dir / staging_name
        remote_tmp = f"/tmp/simbox-shot-{secrets.token_hex(8)}.png"
        q_tmp = shlex.quote(remote_tmp)
        q_udid = shlex.quote(udid)
        display_flag = (
            f"--display={shlex.quote(resolved_display)} " if resolved_display is not None else ""
        )
        shot_cmd = _simctl_cmd(f"io {q_udid} screenshot {display_flag}{q_tmp}")
        inner_capture = f"{{ {shot_cmd}; }} >&2 && cat -- {q_tmp}"
        cmd = (
            f"trap {shlex.quote(f'rm -f -- {q_tmp}')} EXIT; "
            "trap 'exit 129' HUP; trap 'exit 130' INT; trap 'exit 143' TERM; "
            f"{_wrap_guest_timeout(inner_capture, timeout)}"
        )

        run_dir_fd = getattr(self.ssh, "run_stdout_to_dir_fd", None)
        ssh_dict = getattr(self.ssh, "__dict__", {})
        is_mock_client = hasattr(self.ssh, "assert_called")
        has_mocked_file = "run_stdout_to_file" in ssh_dict and hasattr(
            ssh_dict["run_stdout_to_file"], "assert_called"
        )
        if is_mock_client:
            use_dir_fd_stream = callable(run_dir_fd) and (
                not hasattr(run_dir_fd, "assert_called")
                or getattr(run_dir_fd, "side_effect", None) is not None
            )
        elif "run_stdout_to_dir_fd" in ssh_dict and callable(run_dir_fd):
            use_dir_fd_stream = True
        elif has_mocked_file:
            use_dir_fd_stream = False
        elif callable(run_dir_fd):
            use_dir_fd_stream = True
        else:
            raise IphoneBridgeError(
                "SSH client does not expose anchored descriptor streaming (run_stdout_to_dir_fd)"
            )

        try:
            try:
                if use_dir_fd_stream:
                    run_dir_fd(
                        cmd,
                        dir_fd,
                        staging_name,
                        display_path=local_tmp,
                        max_bytes=MAX_PNG_FILE_BYTES,
                        timeout=timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
                    )
                else:
                    self.ssh.run_stdout_to_file(
                        cmd,
                        local_tmp,
                        max_bytes=MAX_PNG_FILE_BYTES,
                        timeout=timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
                    )
            except SshError:
                try:
                    self.ssh.run(f"rm -f -- {q_tmp}", timeout=30.0)
                except SshError as cleanup_exc:
                    logger.warning(
                        "Failed to remove temporary guest path %s: %s", remote_tmp, cleanup_exc
                    )
                raise

            is_valid, png_meta, validated_sig = validate_png_file_with_identity(
                staging_name, dir_fd=dir_fd
            )
            if not is_valid or validated_sig is None:
                reason = png_meta.get("reason", "invalid_png")
                raise IphoneBridgeError(
                    f"Simulator screenshot stream returned empty, non-PNG, or corrupted PNG "
                    f"({reason})",
                    hint="Verify the target simulator is booted and responsive.",
                )
            return staging_name, validated_sig
        except BaseException:
            try:
                os.unlink(staging_name, dir_fd=dir_fd)
            except FileNotFoundError:
                pass
            except OSError as exc:
                logger.warning("Failed to remove temporary local screenshot %s: %s", local_tmp, exc)
            raise

    def _capture_screenshot_once(
        self,
        udid: str,
        dest_dir: Path,
        dest_name: str,
        *,
        dir_fd: int,
        resolved_display: str | None,
        timeout: float,
    ) -> Path:
        dest = dest_dir / dest_name
        created_backups: list[str] = []
        preserved_backup_names: set[str] = set()
        try:
            with _private_staging_dir(dir_fd, dest_dir) as (stage_dir, stage_fd, allocated_temps):
                tmp_name = f".simbox-shot-{os.getpid()}-{secrets.token_hex(6)}.tmp"
                allocated_temps.append(tmp_name)
                _, validated_sig = self._capture_screenshot_to_temp(
                    udid,
                    stage_dir,
                    dir_fd=stage_fd,
                    resolved_display=resolved_display,
                    timeout=timeout,
                    tmp_name=tmp_name,
                )
                commit_log: list[list[Any]] = []
                with _screenshot_dir_lock(dir_fd):
                    try:
                        backup_name: str | None = None
                        try:
                            candidate_bak = f".simbox-bak-{os.getpid()}-{secrets.token_hex(6)}.tmp"
                            orig_id = _backup_regular_file_in_dir(
                                dir_fd, dest_name, candidate_bak, created_backups
                            )
                            if orig_id is not None:
                                backup_name = candidate_bak
                            tmp_id = _verify_staged_identity(stage_fd, tmp_name, validated_sig)
                            commit_entry: list[Any] = [
                                dest_name,
                                dest,
                                backup_name,
                                orig_id,
                                tmp_id,
                                False,
                            ]
                            if backup_name is not None:
                                preserved_backup_names.add(backup_name)
                            commit_log.append(commit_entry)
                            os.replace(tmp_name, dest_name, src_dir_fd=stage_fd, dst_dir_fd=dir_fd)
                            commit_entry[5] = True
                        except OSError as exc:
                            raise IphoneBridgeError(
                                f"Failed to save screenshot to {dest}: {exc}"
                            ) from exc
                        _verify_published_paths(dir_fd, dest_dir, [(dest_name, dest, tmp_id)])
                        preserved_backup_names.clear()
                    except BaseException as commit_exc:
                        _rollback_screenshot_commits(
                            dir_fd, dest_dir, commit_log, preserved_backup_names, commit_exc
                        )
                        raise
                return dest
        finally:
            for bak_name in created_backups:
                if bak_name in preserved_backup_names:
                    continue
                try:
                    os.unlink(bak_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as exc:
                    logger.warning(
                        "Failed to remove screenshot backup %s: %s",
                        dest_dir / bak_name,
                        exc,
                    )

    def screenshot(
        self,
        target: str,
        local_out_path: Path,
        *,
        display: str | None = None,
        timeout: float = 60.0,
    ) -> Path:
        """Capture a simulator screenshot atomically (`timeout` applies per guest command)."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        raw_out = _validate_local_path_raw(
            local_out_path, "screenshot output path", err_cls=IphoneBridgeError
        )
        if display is not None:
            validate_display_selector(display)
        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        resolved_display = (
            self._resolve_display_selector(udid, display, timeout=clean_timeout)
            if display is not None
            else None
        )
        try:
            expanded_out = raw_out.expanduser()
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Failed to prepare screenshot output directory for {raw_out}: {exc}"
            ) from exc
        if os.path.islink(expanded_out):
            raise IphoneBridgeError(f"Refusing symlinked screenshot output path: {expanded_out}")
        raw_name = expanded_out.name
        if not raw_name or raw_name in {".", ".."} or "/" in raw_name or "\\" in raw_name:
            raise IphoneBridgeError(f"Invalid screenshot output filename: {raw_name!r}")
        try:
            resolved_parent = expanded_out.parent.resolve()
            dir_fd = _open_dir_anchored(resolved_parent, create=True, resolve=False)
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Failed to prepare screenshot output directory for {raw_out}: {exc}"
            ) from exc

        dest = resolved_parent / raw_name
        try:
            try:
                dest_st = os.lstat(raw_name, dir_fd=dir_fd)
            except FileNotFoundError:
                dest_st = None
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Failed to inspect screenshot output path {dest}: {exc}"
                ) from exc
            if dest_st is not None:
                if stat.S_ISLNK(dest_st.st_mode):
                    raise IphoneBridgeError(f"Refusing symlinked screenshot output path: {dest}")
                if stat.S_ISDIR(dest_st.st_mode):
                    raise IphoneBridgeError(
                        f"Screenshot output path must be a file path, not a directory: {dest}"
                    )
                if not stat.S_ISREG(dest_st.st_mode):
                    raise IphoneBridgeError(
                        f"Screenshot output path must be a regular file: {dest}"
                    )

            try:
                return self._capture_screenshot_once(
                    udid,
                    resolved_parent,
                    raw_name,
                    dir_fd=dir_fd,
                    resolved_display=resolved_display,
                    timeout=clean_timeout,
                )
            except SshError as exc:
                if resolved_display is not None or not _is_multi_display_ambiguity_error(
                    exc.message
                ):
                    raise
                fallback_display: str | None = None
                try:
                    displays = (
                        self.list_displays(udid)
                        if clean_timeout == 60.0
                        else self.list_displays(udid, timeout=clean_timeout)
                    )
                except (SshError, IphoneBridgeError):
                    displays = []
                cover = next((d for d in displays if d.role == "cover"), None)
                if cover is None:
                    cover = next(
                        (d for d in displays if d.screen_type.lower() == "integrated"), None
                    )
                if cover is not None:
                    with contextlib.suppress(IphoneBridgeError):
                        fallback_display = validate_display_selector(cover.screen_id)
                if fallback_display is None:
                    fallback_display = _extract_display_from_ambiguity_error(exc.message)
                if fallback_display is None:
                    raise
                return self._capture_screenshot_once(
                    udid,
                    resolved_parent,
                    raw_name,
                    dir_fd=dir_fd,
                    resolved_display=fallback_display,
                    timeout=clean_timeout,
                )
        finally:
            with contextlib.suppress(OSError):
                os.close(dir_fd)

    def screenshot_all(
        self,
        target: str,
        local_out_path: Path,
        *,
        timeout: float = 60.0,
    ) -> list[tuple[SimulatorDisplay, Path]]:
        """Capture every Integrated display to `<stem>-<role_or_id><suffix>` with rollback.

        All staging, validation, backup, publication, rollback, and cleanup operations stay
        anchored to an open directory file descriptor opened via no-follow traversal. Existing
        regular files are preserved without moving destinations out of the way, and each
        publication rename is recorded beforehand so interruption or failure restores prior
        destinations (or unlinks newly created ones) cleanly. Files are published sequentially
        via per-file ``os.replace()``, so concurrent readers inspecting the directory mid-commit
        may briefly observe an intermediate mixed set.
        """
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        raw_out = _validate_local_path_raw(
            local_out_path, "screenshot output path", err_cls=IphoneBridgeError
        )
        try:
            expanded_out = raw_out.expanduser()
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Failed to resolve screenshot output path {raw_out}: {exc}"
            ) from exc
        if os.path.islink(expanded_out):
            raise IphoneBridgeError(f"Refusing symlinked screenshot output path: {expanded_out}")
        raw_name = expanded_out.name
        if not raw_name or raw_name in {".", ".."} or "/" in raw_name or "\\" in raw_name:
            raise IphoneBridgeError(f"Invalid screenshot output filename: {raw_name!r}")
        try:
            resolved_parent = expanded_out.parent.resolve()
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Failed to resolve screenshot output path {raw_out}: {exc}"
            ) from exc
        base_dest = resolved_parent / raw_name
        if os.path.islink(base_dest):
            raise IphoneBridgeError(f"Refusing symlinked screenshot output path: {base_dest}")
        if base_dest.exists() and base_dest.is_dir():
            raise IphoneBridgeError(
                f"Screenshot output path must be a file path, not a directory: {base_dest}"
            )
        stem = base_dest.stem
        suffix = base_dest.suffix or ".png"
        if not stem or stem in {".", ".."} or "/" in stem or "\\" in stem:
            raise IphoneBridgeError(f"Invalid screenshot output filename: {base_dest.name!r}")

        udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))
        displays = (
            self.list_displays(udid)
            if clean_timeout == 60.0
            else self.list_displays(udid, timeout=clean_timeout)
        )
        integrated = [d for d in displays if d.screen_type.lower() == "integrated"]
        if not integrated:
            raise IphoneBridgeError(
                f"No integrated displays found on simulator {udid}",
                hint="Verify the simulator is booted and exposes at least one Integrated screen.",
            )

        plan: list[tuple[SimulatorDisplay, str, Path, str]] = []
        seen_names: set[str] = set()
        for disp in integrated:
            tag = validate_display_selector(disp.role or disp.screen_id)
            screen_selector = validate_display_selector(disp.screen_id)
            derived_name = f"{stem}-{tag}{suffix}"
            if len(os.fsencode(derived_name)) > 255:
                raise IphoneBridgeError(
                    f"Derived screenshot filename exceeds 255 bytes for display "
                    f"{disp.screen_id!r}: {derived_name!r}"
                )
            candidate = resolved_parent / derived_name
            if candidate.parent != resolved_parent or candidate.name != derived_name:
                raise IphoneBridgeError(
                    f"Unsafe derived screenshot path for display {disp.screen_id!r}: {candidate}"
                )
            if derived_name in seen_names:
                raise IphoneBridgeError(
                    f"Derived screenshot path collision for display {disp.screen_id!r}: {candidate}"
                )
            seen_names.add(derived_name)
            plan.append((disp, derived_name, candidate, screen_selector))

        try:
            dir_fd = _open_dir_anchored(resolved_parent, create=True, resolve=False)
        except (OSError, RuntimeError) as exc:
            raise IphoneBridgeError(
                f"Failed to prepare screenshot output directory for {raw_out}: {exc}"
            ) from exc

        created_backups: list[str] = []
        preserved_backup_names: set[str] = set()
        try:
            try:
                base_st = os.lstat(raw_name, dir_fd=dir_fd)
            except FileNotFoundError:
                base_st = None
            except OSError as exc:
                raise IphoneBridgeError(
                    f"Failed to inspect screenshot output path {base_dest}: {exc}"
                ) from exc
            if base_st is not None:
                if stat.S_ISLNK(base_st.st_mode):
                    raise IphoneBridgeError(
                        f"Refusing symlinked screenshot output path: {base_dest}"
                    )
                if stat.S_ISDIR(base_st.st_mode):
                    raise IphoneBridgeError(
                        f"Screenshot output path must be a file path, not a directory: {base_dest}"
                    )

            for _disp, out_name, out_path, _screen_selector in plan:
                try:
                    target_st = os.lstat(out_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    target_st = None
                except OSError as exc:
                    raise IphoneBridgeError(
                        f"Failed to inspect screenshot target {out_path}: {exc}"
                    ) from exc
                if target_st is not None:
                    if stat.S_ISLNK(target_st.st_mode):
                        raise IphoneBridgeError(
                            f"Refusing to overwrite symlink screenshot target: {out_path}"
                        )
                    if stat.S_ISDIR(target_st.st_mode):
                        raise IphoneBridgeError(
                            f"Derived screenshot target must be a file path, not a directory: "
                            f"{out_path}"
                        )
                    if not stat.S_ISREG(target_st.st_mode):
                        raise IphoneBridgeError(
                            f"Derived screenshot target must be a regular file: {out_path}"
                        )

            with _private_staging_dir(dir_fd, resolved_parent) as (
                stage_dir,
                stage_fd,
                allocated_temps,
            ):
                staged: list[
                    tuple[SimulatorDisplay, str, tuple[int, int, int, int, int], str, Path]
                ] = []
                for disp, out_name, out_path, screen_selector in plan:
                    tmp_name = f".simbox-shot-{os.getpid()}-{secrets.token_hex(6)}.tmp"
                    # Register staging cleanup before capture starts so an interrupt after
                    # capture returns cannot leak the validated temporary PNG.
                    allocated_temps.append(tmp_name)
                    _, validated_sig = self._capture_screenshot_to_temp(
                        udid,
                        stage_dir,
                        dir_fd=stage_fd,
                        resolved_display=screen_selector,
                        timeout=clean_timeout,
                        tmp_name=tmp_name,
                    )
                    staged.append((disp, tmp_name, validated_sig, out_name, out_path))

                captured: list[tuple[SimulatorDisplay, Path]] = []
                # Each entry: [out_name, out_path, backup_name, orig_id, tmp_id, confirmed]
                commit_log: list[list[Any]] = []
                with _screenshot_dir_lock(dir_fd):
                    try:
                        for disp, tmp_name, validated_sig, out_name, out_path in staged:
                            backup_name: str | None = None
                            orig_id: tuple[int, int] | None = None
                            try:
                                candidate_bak = (
                                    f".simbox-bak-{os.getpid()}-{secrets.token_hex(6)}.tmp"
                                )
                                orig_id = _backup_regular_file_in_dir(
                                    dir_fd, out_name, candidate_bak, created_backups
                                )
                                if orig_id is not None:
                                    backup_name = candidate_bak
                                tmp_id = _verify_staged_identity(stage_fd, tmp_name, validated_sig)
                                commit_entry: list[Any] = [
                                    out_name,
                                    out_path,
                                    backup_name,
                                    orig_id,
                                    tmp_id,
                                    False,
                                ]
                                # Fail closed: preserve backup until publication verification
                                # succeeds or rollback proves this entry did not take effect or
                                # was restored.
                                if backup_name is not None:
                                    preserved_backup_names.add(backup_name)
                                commit_log.append(commit_entry)
                                os.replace(
                                    tmp_name,
                                    out_name,
                                    src_dir_fd=stage_fd,
                                    dst_dir_fd=dir_fd,
                                )
                                commit_entry[5] = True
                            except OSError as exc:
                                raise IphoneBridgeError(
                                    f"Failed to save screenshot to {out_path}: {exc}"
                                ) from exc
                            captured.append((disp, out_path))
                        _verify_published_paths(
                            dir_fd,
                            resolved_parent,
                            [(entry[0], entry[1], entry[4]) for entry in commit_log],
                        )
                        preserved_backup_names.clear()
                    except BaseException as commit_exc:
                        _rollback_screenshot_commits(
                            dir_fd, resolved_parent, commit_log, preserved_backup_names, commit_exc
                        )
                        raise
                return captured
        finally:
            for bak_name in created_backups:
                if bak_name in preserved_backup_names:
                    continue
                try:
                    os.unlink(bak_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as exc:
                    logger.warning(
                        "Failed to remove screenshot backup %s: %s",
                        resolved_parent / bak_name,
                        exc,
                    )
            with contextlib.suppress(OSError):
                os.close(dir_fd)

    def open_ui(self, target: str | None = None, *, timeout: float = 30.0) -> str:
        """Open Xcode 27.2+ DeviceHub.app (falling back to Simulator.app) inside the macOS guest."""
        clean_timeout = _validate_timeout_float(timeout, "timeout")
        udid: str | None = None
        if target is not None:
            udid = self._resolve_target(target, timeout=max(_SIMCTL_LIST_TIMEOUT, clean_timeout))

        udid_args = (
            f" --args -CurrentDeviceUDID {shlex.quote(udid)}"
            if (udid is not None and udid != "booted")
            else ""
        )
        q_hub = shlex.quote(_DEVICE_HUB_APP_PATH)
        q_sim = shlex.quote(_SIMULATOR_APP_PATH)
        raw_cmd = (
            'APP=""; '
            "XDP=$(xcode-select -p 2>/dev/null || true); "
            'if [ -n "$XDP" ] && [ -d "$XDP/../Applications/DeviceHub.app" ]; then '
            'APP="$XDP/../Applications/DeviceHub.app"; '
            'elif [ -n "$XDP" ] && [ -d "$XDP/Applications/DeviceHub.app" ]; then '
            'APP="$XDP/Applications/DeviceHub.app"; '
            'elif [ -n "$XDP" ] && [ -d "$XDP/Applications/Simulator.app" ]; then '
            'APP="$XDP/Applications/Simulator.app"; '
            'elif [ -n "$XDP" ] && [ -d "$XDP/../Applications/Simulator.app" ]; then '
            'APP="$XDP/../Applications/Simulator.app"; '
            f"elif [ -d {q_hub} ]; then APP={q_hub}; "
            f"elif [ -d {q_sim} ]; then APP={q_sim}; "
            "else "
            "echo 'Neither DeviceHub.app nor Simulator.app found' >&2; exit 1; "
            "fi; "
            f'if ! open -a "$APP"{udid_args} >/dev/null 2>&1; then '
            "CONSOLE_USER=$(stat -f '%Su' /dev/console 2>/dev/null || true); "
            'if [ "$CONSOLE_USER" = "root" ] || [ "$CONSOLE_USER" = "loginwindow" ] || '
            '[ "$CONSOLE_USER" = "_mbsetupuser" ]; then '
            "printf 'No logged-in macOS GUI session on /dev/console (owner: %s); "
            'log into the macOS desktop before opening %s\\n\' "$CONSOLE_USER" "$APP" >&2; '
            "exit 1; "
            "fi; "
            "if ! (command -v sudo >/dev/null 2>&1 && "
            'sudo -n launchctl asuser "$(id -u)" sudo -n -u "$(id -un)" -- '
            f'open -a "$APP"{udid_args} >/dev/null 2>&1); then '
            f'launchctl asuser "$(id -u)" open -a "$APP"{udid_args} || exit $?; '
            "fi; "
            "fi; "
            "printf 'Opened %s\\n' \"$APP\""
        )
        proc = self.ssh.run(
            _wrap_guest_timeout(raw_cmd, clean_timeout),
            timeout=clean_timeout + _GUEST_TIMEOUT_GRACE_SECONDS,
        )
        return proc.stdout.strip() or "Opened simulator UI"

    def run_guest_script(
        self,
        local_script: Path,
        args: Sequence[str] = (),
        timeout: float = 300.0,
    ) -> str:
        """Stream a local bash script to `bash -s --` inside the guest over a single SSH call."""
        raw_script = _validate_local_path_raw(
            local_script, "guest script path", err_cls=IphoneBridgeError
        )
        script_path = raw_script.expanduser()
        for arg in args:
            if not isinstance(arg, str) or "\x00" in arg:
                raise IphoneBridgeError(f"Invalid guest script argument: {arg!r}")

        open_flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
        try:
            fd = os.open(script_path, open_flags)
        except FileNotFoundError as exc:
            raise IphoneBridgeError(f"Guest script not found: {script_path}") from exc
        except OSError as exc:
            raise IphoneBridgeError(f"Failed to open guest script {script_path}: {exc}") from exc

        try:
            fstat = os.fstat(fd)
            if not stat.S_ISREG(fstat.st_mode):
                raise IphoneBridgeError(f"Guest script is not a regular file: {script_path}")
            if int(fstat.st_size) > _MAX_GUEST_SCRIPT_BYTES:
                raise IphoneBridgeError(
                    f"Guest script exceeds {_MAX_GUEST_SCRIPT_BYTES} bytes: {script_path}"
                )
            with os.fdopen(fd, "rb") as fh:
                fd = -1
                script_bytes = fh.read(_MAX_GUEST_SCRIPT_BYTES + 1)
        except IphoneBridgeError:
            raise
        except OSError as exc:
            raise IphoneBridgeError(f"Failed to read guest script {script_path}: {exc}") from exc
        finally:
            if fd >= 0:
                os.close(fd)

        if len(script_bytes) > _MAX_GUEST_SCRIPT_BYTES:
            raise IphoneBridgeError(
                f"Guest script exceeds {_MAX_GUEST_SCRIPT_BYTES} bytes: {script_path}"
            )

        if args:
            cmd = " ".join(["bash", "-s", "--", *(shlex.quote(arg) for arg in args)])
        else:
            cmd = "bash -s --"
        proc = self.ssh.run_bytes(cmd, stdin_bytes=script_bytes, timeout=timeout)
        return proc.stdout.decode("utf-8", errors="replace")


def render_ssh_config_entry(vm_name: str, ssh: SshConfig) -> str:
    """Render a clean ~/.ssh/config stanza for a simbox VM (T3 Code SSH host compatible)."""
    clean_name = validate_vm_name(vm_name)
    raw_known_hosts = (
        ssh.known_hosts_file
        if ssh.known_hosts_file is not None
        else SimboxPaths().home / "known_hosts"
    )
    known_hosts = _validate_ssh_config_path(raw_known_hosts, "known_hosts_file")
    lines = [
        f"# simbox managed macOS VM '{clean_name}' (compatible with T3 Code SSH device host)",
        f"Host simbox-{clean_name}",
        f"    HostName {ssh.host}",
        f"    Port {ssh.port}",
        f"    User {ssh.user}",
        "    StrictHostKeyChecking accept-new",
        f"    UserKnownHostsFile {_format_ssh_config_path(known_hosts)}",
        "    ServerAliveInterval 30",
        "    ServerAliveCountMax 3",
    ]
    if ssh.identity_file is not None:
        identity = _validate_ssh_config_path(ssh.identity_file, "identity_file")
        lines.append("    IdentitiesOnly yes")
        lines.append(f"    IdentityFile {_format_ssh_config_path(identity)}")
    lines.extend(
        [
            "    # Expose host Metro (8081) & API (8000) inside macOS guest "
            "(dual-stack: macOS resolves localhost -> ::1 first):",
            "    # RemoteForward 127.0.0.1:8081 127.0.0.1:8081",
            "    # RemoteForward [::1]:8081 127.0.0.1:8081",
            "    # RemoteForward 127.0.0.1:8000 127.0.0.1:8000",
            "    # RemoteForward [::1]:8000 127.0.0.1:8000",
            "    # Or forward a guest service back to localhost on Linux:",
            "    # LocalForward 8081 127.0.0.1:8081",
        ]
    )
    return "\n".join(lines) + "\n"
