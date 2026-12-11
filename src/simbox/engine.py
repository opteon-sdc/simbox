from __future__ import annotations

import contextlib
import ctypes
import errno
import fcntl
import hashlib
import hmac
import json
import logging
import os
import platform
import re
import secrets
import shlex
import shutil
import stat
import subprocess
import tempfile
import time
import urllib.parse
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from datetime import UTC, datetime
from pathlib import Path, PurePosixPath
from typing import TYPE_CHECKING, Any, BinaryIO

if TYPE_CHECKING:
    import urllib.request

from simbox import __version__, progress
from simbox.errors import (
    ChecksumMismatchError,
    DiskSpaceError,
    EngineInstallError,
    SubprocessError,
    UnsafeArchiveError,
)
from simbox.paths import (
    XDG_DATA_HOME_ENV,
    SimboxPaths,
    atomic_write_json,
    atomic_write_text,
    find_engine_tool,
    find_qemu_binary,
    find_reims_ctl,
    is_generic_system_root,
)
from simbox.streaming import run_streaming, tidy_output

REIMS_RELEASES_API = "https://api.github.com/repos/steelbrain/reims-vgpu/releases"
REIMS_REPO_URL = "https://github.com/steelbrain/reims-vgpu.git"
USER_AGENT = f"simbox/{__version__}"

MIN_INSTALL_FREE_BYTES = 4 * 1024 * 1024 * 1024  # 4 GiB
MAX_ARCHIVE_MEMBERS = 20_000
MAX_ARCHIVE_UNCOMPRESSED_BYTES = 4 * 1024 * 1024 * 1024  # 4 GiB
MAX_RELEASES_JSON_BYTES = 2 * 1024 * 1024  # 2 MiB
MAX_CHECKSUMS_BYTES = 1 * 1024 * 1024  # 1 MiB
MAX_ARCHIVE_DOWNLOAD_BYTES = 2 * 1024 * 1024 * 1024  # 2 GiB
_MAX_REDIRECTS = 5

_ALLOWED_API_HOSTS: frozenset[str] = frozenset({"api.github.com"})
_ALLOWED_DOWNLOAD_HOSTS: frozenset[str] = frozenset(
    {
        "github.com",
        "objects.githubusercontent.com",
        "release-assets.githubusercontent.com",
    }
)

logger = logging.getLogger(__name__)

_SHA256_CHUNK_SIZE = 1024 * 1024  # 1 MiB
_DOWNLOAD_CHUNK_SIZE = 256 * 1024  # 256 KiB
_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}\Z")
_SAFE_SEGMENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$")
_GIT_REF_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._/-]{0,127}$")
_FULL_SHA_RE = re.compile(r"^[0-9a-fA-F]{40}(?:[0-9a-fA-F]{24})?$")
_LDD_MISSING_RE = re.compile(r"^\s*([^\s=>]+)\s*=>\s*not found\b")
_LDCONFIG_LEFT_RE = re.compile(r"^\s*([^\s(]+)\s*\(([^)]*)\)\s*$")
_MACHINE_ABI_QUALIFIER: dict[str, str] = {
    "x86_64": "x86-64",
    "amd64": "x86-64",
    "aarch64": "aarch64",
    "arm64": "aarch64",
}
_LDCONFIG_FALLBACK_PATHS: tuple[Path, ...] = (
    Path("/sbin/ldconfig"),
    Path("/usr/sbin/ldconfig"),
)
_SPICE_LIB_CANDIDATES: tuple[Path, ...] = (
    Path("/usr/lib64/libspice-server.so"),
    Path("/usr/lib64/libspice-server.so.1"),
    Path("/usr/lib/x86_64-linux-gnu/libspice-server.so.1"),
    Path("/usr/lib/x86_64-linux-gnu/libspice-server.so"),
    Path("/usr/lib/aarch64-linux-gnu/libspice-server.so.1"),
    Path("/usr/lib/aarch64-linux-gnu/libspice-server.so"),
    Path("/usr/lib/libspice-server.so"),
    Path("/usr/lib/libspice-server.so.1"),
)
_CASE_ARM_BODY_RE = r"(?:(?!;;|;&|^[ \t]*esac(?:\s|;|#|$)).)*?"
_LINUX_X64_CASE_RE = re.compile(
    rf"(^[ \t]*Linux/x86_64\){_CASE_ARM_BODY_RE}^[ \t]*QEMU_CONFIGURE=)(\([^)]*\))",
    flags=re.DOTALL | re.MULTILINE,
)
_MARCH_FLAG_RE = re.compile(r"(?:^|\s)-march=(\S+)")
_RUSTFLAGS_TARGET_CPU_RE = re.compile(r"(?:^|\s)(?:-C\s*|--codegen(?:\s+|=))target[-_]cpu=")
_TARGET_CPU_PREFIXES: tuple[str, ...] = ("target-cpu=", "target_cpu=")
_COMBINED_TARGET_CPU_PREFIXES: tuple[str, ...] = (
    "-Ctarget-cpu=",
    "-Ctarget_cpu=",
    "--codegen=target-cpu=",
    "--codegen=target_cpu=",
)
_MAX_SOURCE_PATCH_FILE_BYTES = 2 * 1024 * 1024  # 2 MiB
_MAX_MANIFEST_BYTES = 256 * 1024  # 256 KiB
_BINARY_HASH_CHUNK_SIZE = 64 * 1024  # 64 KiB
_MAX_BINARY_HASH_BYTES = 512 * 1024 * 1024  # 512 MiB
_MAX_TCG_TB_SIZE_MB = 1_048_576
_PKG_CONFIG_NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._+-]{0,127}\Z")
_PKG_CONFIG_VERSION_RE = re.compile(r"^[0-9]+(?:\.[0-9]+)*\Z")
_MIN_LIBURING_VERSION = "0.3"
_BASH_UNQUOTED_SEPARATORS: tuple[str, ...] = (" ", "\t", "\n")
_MEMTOTAL_RE = re.compile(r"^MemTotal:\s+([0-9]+)\s*kB\s*$")
_PROC_MEMINFO = Path("/proc/meminfo")
_MAX_MEMINFO_BYTES = 256 * 1024
_MAX_MEMINFO_KB_DIGITS = 20
_MIN_TCG_TB_2G_RAM_BYTES = 12 * 1024 * 1024 * 1024  # 12 GiB
_DEFAULT_TCG_TB_SIZE_MB = 2048
_SOURCE_INSTALL_LOCK_NAME = ".source-install.lock"
_SHARED_SOURCE_INSTALL_LOCK_NAME = ".simbox-source-install.lock"
_HOST_RS_VMAPPLE_TCG_LINE = '(Profile::VmappleArm64, "tcg") => "tcg,thread=multi",'
_QEMU_RS_VIRTIO_BLOCK = (
    "        DiskController::Virtio => push(&[\n"
    '            "-object",\n'
    '            "iothread,id=io0",\n'
    '            "-drive",\n'
    '            &format!("{disk},discard=unmap"),\n'
    '            "-device",\n'
    '            "virtio-blk-pci,drive=disk,iothread=io0,addr=0x6",\n'
    "        ]),"
)
_QEMU_RS_VIRTIO_PATCHED_URING = (
    "        DiskController::Virtio => {\n"
    '            #[cfg(target_os = "linux")]\n'
    "            fn simbox_io_uring_usable(\n"
    "                extra_env: &std::collections::BTreeMap<String, String>,\n"
    "            ) -> bool {\n"
    "                let disabled = extra_env\n"
    '                    .get("REIMS_DISABLE_IO_URING")\n'
    "                    .map(String::as_str)\n"
    "                    .map_or_else(\n"
    '                        || std::env::var("REIMS_DISABLE_IO_URING").as_deref() == Ok("1"),\n'
    '                        |v| v == "1",\n'
    "                    );\n"
    "                if disabled {\n"
    "                    return false;\n"
    "                }\n"
    "                let mut params = [0u64; 15];\n"
    "                let fd = unsafe {\n"
    "                    libc::syscall(\n"
    "                        libc::SYS_io_uring_setup,\n"
    "                        1u32 as libc::c_uint,\n"
    "                        params.as_mut_ptr().cast::<libc::c_void>(),\n"
    "                    )\n"
    "                };\n"
    "                if fd >= 0 {\n"
    "                    unsafe { libc::close(fd as libc::c_int) };\n"
    "                    true\n"
    "                } else {\n"
    "                    false\n"
    "                }\n"
    "            }\n"
    '            #[cfg(not(target_os = "linux"))]\n'
    "            fn simbox_io_uring_usable(\n"
    "                _extra_env: &std::collections::BTreeMap<String, String>,\n"
    "            ) -> bool {\n"
    "                false\n"
    "            }\n"
    "            let use_uring =\n"
    "                ctx.host.os == Os::Linux && simbox_io_uring_usable(&c.extra_env);\n"
    '            let aio_opt = if use_uring { ",aio=io_uring" } else { "" };\n'
    "            push(&[\n"
    '                "-object",\n'
    '                "iothread,id=io0",\n'
    '                "-drive",\n'
    '                &format!("{disk},discard=unmap{aio_opt}"),\n'
    '                "-device",\n'
    '                "virtio-blk-pci,drive=disk,iothread=io0,num-queues=4,addr=0x6",\n'
    "            ]);\n"
    "        }"
)
_QEMU_RS_VIRTIO_PATCHED_NO_URING = (
    "        DiskController::Virtio => push(&[\n"
    '            "-object",\n'
    '            "iothread,id=io0",\n'
    '            "-drive",\n'
    '            &format!("{disk},discard=unmap"),\n'
    '            "-device",\n'
    '            "virtio-blk-pci,drive=disk,iothread=io0,num-queues=4,addr=0x6",\n'
    "        ]),"
)
_QEMU_RS_VMAPPLE_BLOCK = (
    "    push(&[\n"
    '        "-drive",\n'
    '        &format!("file={aux},if=pflash,format=raw"),\n'
    '        "-drive",\n'
    '        &format!("file={disk},if=pflash,format={format}"),\n'
    '        "-drive",\n'
    '        &format!("file={aux},if=none,id=aux,format=raw"),\n'
    '        "-drive",\n'
    '        &format!("file={disk},if=none,id=root,format={format}"),\n'
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=aux,drive=aux",\n'
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=root,drive=root",\n'
    "    ]);"
)
_QEMU_RS_VMAPPLE_PATCHED_URING = (
    "    let vmapple_aio_opt = {\n"
    '        #[cfg(target_os = "linux")]\n'
    "        fn simbox_io_uring_usable(\n"
    "            extra_env: &std::collections::BTreeMap<String, String>,\n"
    "        ) -> bool {\n"
    "            let disabled = extra_env\n"
    '                .get("REIMS_DISABLE_IO_URING")\n'
    "                .map(String::as_str)\n"
    "                .map_or_else(\n"
    '                    || std::env::var("REIMS_DISABLE_IO_URING").as_deref() == Ok("1"),\n'
    '                    |v| v == "1",\n'
    "                );\n"
    "            if disabled {\n"
    "                return false;\n"
    "            }\n"
    "            let mut params = [0u64; 15];\n"
    "            let fd = unsafe {\n"
    "                libc::syscall(\n"
    "                    libc::SYS_io_uring_setup,\n"
    "                    1u32 as libc::c_uint,\n"
    "                    params.as_mut_ptr().cast::<libc::c_void>(),\n"
    "                )\n"
    "            };\n"
    "            if fd >= 0 {\n"
    "                unsafe { libc::close(fd as libc::c_int) };\n"
    "                true\n"
    "            } else {\n"
    "                false\n"
    "            }\n"
    "        }\n"
    '        #[cfg(not(target_os = "linux"))]\n'
    "        fn simbox_io_uring_usable(\n"
    "            _extra_env: &std::collections::BTreeMap<String, String>,\n"
    "        ) -> bool {\n"
    "            false\n"
    "        }\n"
    "        if ctx.host.os == Os::Linux && simbox_io_uring_usable(&c.extra_env) {\n"
    '            ",aio=io_uring"\n'
    "        } else {\n"
    '            ""\n'
    "        }\n"
    "    };\n"
    "    push(&[\n"
    '        "-object",\n'
    '        "iothread,id=io0",\n'
    '        "-drive",\n'
    '        &format!("file={aux},if=pflash,format=raw"),\n'
    '        "-drive",\n'
    '        &format!("file={disk},if=pflash,format={format}"),\n'
    '        "-drive",\n'
    '        &format!("file={aux},if=none,id=aux,format=raw"),\n'
    '        "-drive",\n'
    "        &format!(\n"
    '            "file={disk},if=none,id=root,format={format}{vmapple_aio_opt},discard=unmap"\n'
    "        ),\n"
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=aux,drive=aux",\n'
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=root,drive=root,iothread=io0",\n'
    "    ]);"
)
_QEMU_RS_VMAPPLE_PATCHED_NO_URING = (
    "    push(&[\n"
    '        "-object",\n'
    '        "iothread,id=io0",\n'
    '        "-drive",\n'
    '        &format!("file={aux},if=pflash,format=raw"),\n'
    '        "-drive",\n'
    '        &format!("file={disk},if=pflash,format={format}"),\n'
    '        "-drive",\n'
    '        &format!("file={aux},if=none,id=aux,format=raw"),\n'
    '        "-drive",\n'
    '        &format!("file={disk},if=none,id=root,format={format},discard=unmap"),\n'
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=aux,drive=aux",\n'
    '        "-device",\n'
    '        "vmapple-virtio-blk-pci,variant=root,drive=root,iothread=io0",\n'
    "    ]);"
)
_QEMU_RS_LEGACY_HDA_BLOCK = (
    "    if c.audio.enabled {\n"
    '        let sound = virtio_sound(vm, ctx, Some(("0x7", "0x8")));\n'
    "        push(&sound.iter().map(String::as_str).collect::<Vec<_>>());\n"
    "        // At ICH9's own slot for it.\n"
    '        push(&["-device", "ich9-intel-hda,id=hda,addr=0x1b"]);\n'
    '        push(&["-device", "hda-output,bus=hda.0,audiodev=snd0"]);\n'
    "    }"
)
_QEMU_RS_LEGACY_HDA_PATCHED = (
    "    if c.audio.enabled {\n"
    '        let sound = virtio_sound(vm, ctx, Some(("0x7", "0x8")));\n'
    "        push(&sound.iter().map(String::as_str).collect::<Vec<_>>());\n"
    '        if c.extra_env.get("REIMS_NO_LEGACY_HDA").map(String::as_str) != Some("1") {\n'
    "            // At ICH9's own slot for it.\n"
    '            push(&["-device", "ich9-intel-hda,id=hda,addr=0x1b"]);\n'
    '            push(&["-device", "hda-output,bus=hda.0,audiodev=snd0"]);\n'
    "        }\n"
    "    }"
)
_COMPANION_TOOLS: tuple[str, ...] = ("reims-vgpu-compile", "reims-restore", "reims-util")
_BIN_COMPANION_TOOLS: tuple[str, ...] = ("reims-restore", "reims-util")

_AT_FDCWD = -100
_RENAME_EXCHANGE = 2


@dataclass(frozen=True)
class ReleaseAsset:
    """Downloadable file asset attached to a GitHub release."""

    name: str
    download_url: str
    size: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "download_url": self.download_url,
            "size": self.size,
        }


@dataclass(frozen=True)
class ReleaseInfo:
    """Selected reims-vgpu Linux x86_64 release metadata."""

    tag: str
    version: str
    name: str
    archive_asset: ReleaseAsset
    checksums_asset: ReleaseAsset
    published_at: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "tag": self.tag,
            "version": self.version,
            "name": self.name,
            "published_at": self.published_at,
            "archive_asset": self.archive_asset.to_dict(),
            "checksums_asset": self.checksums_asset.to_dict(),
        }


@dataclass(frozen=True)
class EngineStatus:
    """Current discovered state of the reims-vgpu engine on this host."""

    installed: bool
    version: str | None
    tag: str | None
    source: str | None
    engine_root: Path | None
    reims_ctl: Path | None
    qemu_x86_64: Path | None
    qemu_aarch64: Path | None
    tools: dict[str, Path | None]
    manifest_path: Path | None
    sha256: str | None = None
    installed_at: str | None = None
    tcg_tb_size_mb: int | None = None
    native_cpu: bool | None = None
    qemu_native_march: bool | None = None
    rust_native_cpu: bool | None = None
    qom_cast_debug_disabled: bool | None = None
    io_uring_enabled: bool | None = None
    io_uring_state: str | None = None
    qemu_storage_tuned: bool | None = None
    virtio_io_uring_patched: bool | None = None
    vmapple_iothread_patched: bool | None = None
    legacy_hda_gated: bool | None = None
    warnings: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        effective_native_cpu = (
            _derive_native_cpu(self.qemu_native_march, self.rust_native_cpu)
            if (self.qemu_native_march is not None or self.rust_native_cpu is not None)
            else self.native_cpu
        )
        return {
            "installed": self.installed,
            "version": self.version,
            "tag": self.tag,
            "source": self.source,
            "engine_root": str(self.engine_root) if self.engine_root else None,
            "reims_ctl": str(self.reims_ctl) if self.reims_ctl else None,
            "qemu_x86_64": str(self.qemu_x86_64) if self.qemu_x86_64 else None,
            "qemu_aarch64": str(self.qemu_aarch64) if self.qemu_aarch64 else None,
            "tools": {name: str(path) if path else None for name, path in self.tools.items()},
            "manifest_path": str(self.manifest_path) if self.manifest_path else None,
            "sha256": self.sha256,
            "installed_at": self.installed_at,
            "tcg_tb_size_mb": self.tcg_tb_size_mb,
            "native_cpu": effective_native_cpu,
            "qemu_native_march": self.qemu_native_march,
            "rust_native_cpu": self.rust_native_cpu,
            "qom_cast_debug_disabled": self.qom_cast_debug_disabled,
            "io_uring_enabled": self.io_uring_enabled,
            "io_uring_state": self.io_uring_state,
            "qemu_storage_tuned": self.qemu_storage_tuned,
            "virtio_io_uring_patched": self.virtio_io_uring_patched,
            "vmapple_iothread_patched": self.vmapple_iothread_patched,
            "legacy_hda_gated": self.legacy_hda_gated,
            "warnings": list(self.warnings),
        }


@dataclass(frozen=True)
class LibCheckResult:
    """Result of running `ldd` on a single engine binary."""

    binary_name: str
    binary_path: Path | None
    present: bool
    missing_libs: tuple[str, ...] = ()
    error: str = ""

    @property
    def ok(self) -> bool:
        return self.present and not self.missing_libs and not self.error

    def to_dict(self) -> dict[str, Any]:
        return {
            "binary_name": self.binary_name,
            "binary_path": str(self.binary_path) if self.binary_path else None,
            "present": self.present,
            "ok": self.ok,
            "missing_libs": list(self.missing_libs),
            "error": self.error,
        }


def _validate_safe_segment(value: str, *, label: str) -> str:
    """Ensure a remote version or asset name is a single safe path segment."""
    if (
        not isinstance(value, str)
        or not value
        or "\x00" in value
        or "/" in value
        or "\\" in value
        or ".." in value
        or not _SAFE_SEGMENT_RE.match(value)
    ):
        raise EngineInstallError(f"Unsafe {label}: {value!r}")
    return value


def _validate_git_ref(ref: str) -> str:
    """Validate a git branch, tag, or commit SHA to block git option/ref injection."""
    if not isinstance(ref, str) or not ref or not _GIT_REF_RE.match(ref):
        raise EngineInstallError(
            f"Invalid git ref: {ref!r}",
            hint="Use a valid branch name, tag, or commit SHA (e.g. master, v1.0.0).",
        )
    if (
        ".." in ref
        or "//" in ref
        or "@{" in ref
        or ref.endswith(".")
        or ref.endswith(".lock")
        or ref.endswith("/")
    ):
        raise EngineInstallError(
            f"Invalid git ref: {ref!r}",
            hint="Use a valid branch name, tag, or commit SHA (e.g. master, v1.0.0).",
        )
    for part in ref.split("/"):
        if not part or part.startswith(".") or part.endswith(".") or part.endswith(".lock"):
            raise EngineInstallError(
                f"Invalid git ref component in {ref!r}",
                hint="Use a valid branch name, tag, or commit SHA (e.g. master, v1.0.0).",
            )
    return ref


def _validate_https_url(url: str, *, allowed_hosts: frozenset[str]) -> str:
    """Validate that url uses HTTPS, has no userinfo, and targets an allowlisted host."""
    try:
        parsed = urllib.parse.urlsplit(url)
    except ValueError as exc:
        raise EngineInstallError(f"Malformed URL {url!r}: {exc}") from exc

    if parsed.scheme.lower() != "https":
        raise EngineInstallError(f"Refusing non-HTTPS URL: {url!r}")
    if parsed.username is not None or parsed.password is not None:
        raise EngineInstallError(f"Refusing URL with embedded credentials: {url!r}")
    hostname = (parsed.hostname or "").lower()
    if hostname not in allowed_hosts:
        allowed = ", ".join(sorted(allowed_hosts))
        raise EngineInstallError(
            f"Refusing request to untrusted host {hostname!r} (allowed: {allowed})"
        )
    return url


def _get_redirect_handler_class() -> type[Any]:
    """Lazily define _AllowlistedRedirectHandler to avoid eager urllib.request imports."""
    existing = globals().get("_AllowlistedRedirectHandler")
    if existing is not None:
        return existing

    import urllib.request

    class _AllowlistedRedirectHandler(urllib.request.HTTPRedirectHandler):
        """Redirect handler enforcing HTTPS, hostname allowlist, and max redirect hops."""

        def __init__(
            self,
            allowed_hosts: frozenset[str],
            *,
            max_redirects: int = _MAX_REDIRECTS,
        ) -> None:
            super().__init__()
            self._allowed_hosts = allowed_hosts
            self._max_redirects = max_redirects
            self._redirect_count = 0

        def redirect_request(
            self,
            req: urllib.request.Request,
            fp: Any,
            code: int,
            msg: str,
            headers: Any,
            newurl: str,
        ) -> urllib.request.Request | None:
            self._redirect_count += 1
            try:
                if self._redirect_count > self._max_redirects:
                    raise EngineInstallError(
                        f"Too many HTTP redirects (>{self._max_redirects}) for {req.full_url}"
                    )
                resolved_url = urllib.parse.urljoin(req.full_url, newurl)
                _validate_https_url(resolved_url, allowed_hosts=self._allowed_hosts)
            except Exception:
                if fp is not None:
                    with contextlib.suppress(Exception):
                        fp.close()
                raise
            return super().redirect_request(req, fp, code, msg, headers, resolved_url)

    globals()["_AllowlistedRedirectHandler"] = _AllowlistedRedirectHandler
    return _AllowlistedRedirectHandler


def __getattr__(name: str) -> Any:
    if name == "_AllowlistedRedirectHandler":
        return _get_redirect_handler_class()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | {"_AllowlistedRedirectHandler"})


def _build_url_opener(allowed_hosts: frozenset[str]) -> urllib.request.OpenerDirector:
    import urllib.request

    handler_cls = _get_redirect_handler_class()
    return urllib.request.build_opener(handler_cls(allowed_hosts, max_redirects=_MAX_REDIRECTS))


def _read_bounded_stream(
    resp: Any,
    *,
    max_bytes: int,
    deadline: float,
    url: str,
    sink: BinaryIO | None = None,
    progress_what: str | None = None,
) -> bytes:
    """Stream from an HTTP response with strict byte limit and wall-clock deadline.

    When ``progress_what`` is set, the CLI activity line shows bytes received (and a
    percentage when the server sent a usable ``Content-Length``).
    """
    chunks: list[bytes] = []
    total_bytes = 0
    expected_total: int | None = None
    if progress_what is not None:
        headers = getattr(resp, "headers", None)
        raw_length = headers.get("Content-Length") if headers is not None else None
        expected_total = progress.parse_content_length(raw_length)
        progress.update(progress.transfer_status(progress_what, 0, expected_total))
    while True:
        if time.monotonic() > deadline:
            raise EngineInstallError(f"Download from {url} exceeded wall-clock deadline")
        chunk = resp.read(_DOWNLOAD_CHUNK_SIZE)
        if not chunk:
            break
        total_bytes += len(chunk)
        if total_bytes > max_bytes:
            raise EngineInstallError(
                f"Response from {url} exceeded size limit of {max_bytes} bytes"
            )
        if sink is not None:
            sink.write(chunk)
        else:
            chunks.append(chunk)
        if progress_what is not None:
            progress.update(progress.transfer_status(progress_what, total_bytes, expected_total))
    return b"" if sink is not None else b"".join(chunks)


def parse_sha256sums(text: str) -> dict[str, str]:
    """Parse standard SHA256SUMS lines (`sha256  file` or `sha256 *file`) into {filename: hex}."""
    checksums: dict[str, str] = {}
    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            raise EngineInstallError(f"Malformed SHA256SUMS entry on line {line_no}: {raw_line!r}")
        digest, raw_name = parts[0], parts[1].strip()
        if not _HEX64_RE.match(digest):
            raise EngineInstallError(
                f"Invalid SHA-256 digest on line {line_no}: {digest!r} (expected 64 hex chars)"
            )
        filename = raw_name.removeprefix("*").removeprefix("./").strip()
        if not filename:
            raise EngineInstallError(f"Empty filename in SHA256SUMS on line {line_no}")
        lowered = digest.lower()
        existing = checksums.get(filename)
        if existing is not None and existing != lowered:
            raise EngineInstallError(f"Conflicting SHA-256 entries for {filename!r} in SHA256SUMS")
        checksums[filename] = lowered

    if not checksums:
        raise EngineInstallError("SHA256SUMS file contained no valid checksum entries")
    return checksums


def _extract_release_assets(
    release: dict[str, Any],
) -> tuple[ReleaseAsset | None, ReleaseAsset | None]:
    archive_asset: ReleaseAsset | None = None
    checksums_asset: ReleaseAsset | None = None

    for asset in release.get("assets", []):
        if not isinstance(asset, dict):
            continue
        name = str(asset.get("name", ""))
        url = str(asset.get("browser_download_url", ""))
        size = int(asset.get("size", 0) or 0)
        if not name or not url:
            continue
        if name.startswith("reims-vgpu-") and name.endswith("-linux-x86_64.tar.gz"):
            archive_asset = ReleaseAsset(name=name, download_url=url, size=size)
        elif name == "SHA256SUMS":
            checksums_asset = ReleaseAsset(name=name, download_url=url, size=size)

    return archive_asset, checksums_asset


def _build_release_info(
    release: dict[str, Any],
    release_tag: str,
    archive_asset: ReleaseAsset,
    checksums_asset: ReleaseAsset,
) -> ReleaseInfo:
    version = release_tag.lstrip("v") or release_tag
    _validate_safe_segment(version, label="release version")
    _validate_safe_segment(archive_asset.name, label="archive asset name")
    return ReleaseInfo(
        tag=release_tag,
        version=version,
        name=str(release.get("name") or release_tag),
        archive_asset=archive_asset,
        checksums_asset=checksums_asset,
        published_at=str(release.get("published_at") or ""),
    )


def select_linux_x86_64_release(
    releases: list[dict[str, Any]],
    tag: str | None = None,
    *,
    include_prerelease: bool = False,
) -> ReleaseInfo:
    """Select the requested tag or newest release with linux-x86_64.tar.gz and SHA256SUMS."""
    if not releases:
        raise EngineInstallError("No releases returned from GitHub API")

    if tag is not None:
        for release in releases:
            if release.get("tag_name") == tag:
                archive_asset, checksums_asset = _extract_release_assets(release)
                if archive_asset is None or checksums_asset is None:
                    raise EngineInstallError(
                        f"Release {tag!r} is missing required "
                        "reims-vgpu-*-linux-x86_64.tar.gz or SHA256SUMS assets"
                    )
                return _build_release_info(release, tag, archive_asset, checksums_asset)
        raise EngineInstallError(f"Release tag {tag!r} was not found in reims-vgpu releases")

    candidates: list[ReleaseInfo] = []
    skipped_prerelease = False
    for release in releases:
        if release.get("draft"):
            continue
        release_tag = str(release.get("tag_name") or "").strip()
        if not release_tag:
            continue
        archive_asset, checksums_asset = _extract_release_assets(release)
        if archive_asset is None or checksums_asset is None:
            continue
        if release.get("prerelease") and not include_prerelease:
            skipped_prerelease = True
            continue
        candidates.append(_build_release_info(release, release_tag, archive_asset, checksums_asset))

    if not candidates:
        if skipped_prerelease and not include_prerelease:
            raise EngineInstallError(
                "No stable reims-vgpu release found (only pre-releases matched). "
                "Re-run with --prerelease or specify --tag <TAG>.",
                hint="Use 'simbox engine install --prerelease' or '--tag <TAG>'.",
            )
        raise EngineInstallError(
            "No published reims-vgpu release found with both reims-vgpu-*-linux-x86_64.tar.gz "
            "and SHA256SUMS. Try --prerelease or --tag <TAG>."
        )

    candidates.sort(key=lambda item: item.published_at or "", reverse=True)
    return candidates[0]


def verify_sha256(file_path: Path, expected_hex: str) -> str:
    """Stream file_path in 1 MiB chunks and verify its SHA-256 digest strictly."""
    if not _HEX64_RE.match(expected_hex):
        raise EngineInstallError(
            f"Expected SHA-256 checksum is malformed: {expected_hex!r} (need 64 hex chars)"
        )
    expected = expected_hex.lower()
    hasher = hashlib.sha256()
    with Path(file_path).open("rb") as handle:
        while chunk := handle.read(_SHA256_CHUNK_SIZE):
            hasher.update(chunk)
    actual = hasher.hexdigest().lower()
    if not hmac.compare_digest(actual, expected):
        raise ChecksumMismatchError(
            f"SHA-256 mismatch for {file_path.name}: expected {expected}, got {actual}",
            expected=expected,
            actual=actual,
            path=Path(file_path),
            hint="Re-download the release archive or check upstream SHA256SUMS.",
        )
    return actual


def _validate_archive_member_path(name: str, *, label: str) -> PurePosixPath:
    if not name or "\x00" in name:
        raise UnsafeArchiveError(f"Archive {label} is empty or contains NUL bytes: {name!r}")
    if "\\" in name:
        raise UnsafeArchiveError(
            f"Archive {label} contains disallowed backslash character: {name!r}"
        )
    if name.startswith("/"):
        raise UnsafeArchiveError(f"Archive {label} uses an absolute path: {name!r}")
    posix = PurePosixPath(name)
    if posix.is_absolute():
        raise UnsafeArchiveError(f"Archive {label} is absolute: {name!r}")
    if ".." in posix.parts:
        raise UnsafeArchiveError(f"Archive {label} contains parent traversal '..': {name!r}")
    return posix


def _resolve_virtual_path(
    dest_root: Path,
    rel_path: PurePosixPath,
    symlinks: dict[Path, Path],
) -> Path:
    """Resolve rel_path against dest_root while tracking archive-internal symlinks."""
    current = dest_root
    for part in rel_path.parts:
        if part in ("", "."):
            continue
        current = (current / part).resolve(strict=False)
        if current in symlinks:
            current = symlinks[current]
        if not current.is_relative_to(dest_root):
            raise UnsafeArchiveError(
                f"Archive entry {rel_path.as_posix()!r} escapes destination directory"
            )
    return current


def _verify_extracted_symlinks(dest_root: Path) -> None:
    """Walk extracted tree without following symlinks and verify every symlink stays inside root."""
    for walk_root, dirnames, filenames in os.walk(dest_root, followlinks=False):
        root_path = Path(walk_root)
        for entry_name in (*dirnames, *filenames):
            entry_path = root_path / entry_name
            if not entry_path.is_symlink():
                continue
            try:
                resolved = entry_path.resolve(strict=False)
            except (OSError, RuntimeError) as exc:
                raise UnsafeArchiveError(
                    f"Extracted symlink {entry_path} could not be safely resolved: {exc}"
                ) from exc
            if not resolved.is_relative_to(dest_root):
                raise UnsafeArchiveError(
                    f"Extracted symlink {entry_path} resolves outside destination directory"
                )


def safe_extract_tar_gz(archive_path: Path, dest_dir: Path) -> Path:
    """Safely extract a .tar.gz archive, blocking tar-slip, special nodes, bombs, and escapes."""
    import tarfile

    dest_dir.mkdir(parents=True, exist_ok=True)
    dest_root = dest_dir.resolve()

    try:
        with tarfile.open(archive_path, mode="r:gz") as tf:
            members = tf.getmembers()
            if len(members) > MAX_ARCHIVE_MEMBERS:
                raise UnsafeArchiveError(
                    f"Archive contains {len(members)} members, exceeding limit of "
                    f"{MAX_ARCHIVE_MEMBERS}"
                )

            symlinks: dict[Path, Path] = {}
            seen_paths: set[PurePosixPath] = set()
            seen_targets: set[Path] = set()
            safe_members: list[tarfile.TarInfo] = []
            total_uncompressed_bytes = 0

            for member in members:
                if member.ischr() or member.isblk() or member.isfifo():
                    raise UnsafeArchiveError(
                        f"Archive member {member.name!r} is a disallowed special device/FIFO node"
                    )
                if not (member.isreg() or member.isdir() or member.issym() or member.islnk()):
                    raise UnsafeArchiveError(
                        f"Archive member {member.name!r} has unsupported tar entry type "
                        f"{member.type!r}"
                    )
                if member.size < 0:
                    raise UnsafeArchiveError(
                        f"Archive member {member.name!r} has negative size {member.size}"
                    )
                total_uncompressed_bytes += member.size
                if total_uncompressed_bytes > MAX_ARCHIVE_UNCOMPRESSED_BYTES:
                    raise UnsafeArchiveError(
                        f"Archive uncompressed size exceeds limit of "
                        f"{MAX_ARCHIVE_UNCOMPRESSED_BYTES} bytes"
                    )

                rel_posix = _validate_archive_member_path(member.name, label="member path")
                if not rel_posix.parts or rel_posix.parts == (".",):
                    if not member.isdir():
                        raise UnsafeArchiveError(
                            f"Archive member {member.name!r} targets archive root "
                            "and is not a directory"
                        )
                    continue

                if rel_posix in seen_paths:
                    raise UnsafeArchiveError(
                        f"Archive contains duplicate member path: {rel_posix.as_posix()!r}"
                    )
                seen_paths.add(rel_posix)

                # Check every ancestor component against earlier symlinks before resolving leaf.
                parent_posix = rel_posix.parent
                resolved_parent = _resolve_virtual_path(dest_root, parent_posix, symlinks)
                target = (resolved_parent / rel_posix.name).resolve(strict=False)
                if not target.is_relative_to(dest_root):
                    raise UnsafeArchiveError(
                        f"Archive member {member.name!r} resolves outside destination directory"
                    )
                if target in seen_targets:
                    raise UnsafeArchiveError(
                        f"Archive contains duplicate resolved path: {rel_posix.as_posix()!r}"
                    )
                seen_targets.add(target)

                if member.issym():
                    linkname = member.linkname
                    if "\\" in linkname:
                        raise UnsafeArchiveError(
                            f"Archive symlink {member.name!r} contains disallowed backslash "
                            f"in target {linkname!r}"
                        )
                    if not linkname or "\x00" in linkname or linkname.startswith("/"):
                        raise UnsafeArchiveError(
                            f"Archive symlink {member.name!r} has unsafe target {linkname!r}"
                        )
                    link_target = (resolved_parent / linkname).resolve(strict=False)
                    if not link_target.is_relative_to(dest_root):
                        raise UnsafeArchiveError(
                            f"Archive symlink {member.name!r} -> {linkname!r} escapes destination"
                        )
                    symlinks[target] = link_target

                elif member.islnk():
                    link_posix = _validate_archive_member_path(
                        member.linkname, label=f"hardlink target for {member.name!r}"
                    )
                    link_target = _resolve_virtual_path(dest_root, link_posix, symlinks)
                    if not link_target.is_relative_to(dest_root):
                        raise UnsafeArchiveError(
                            f"Archive hardlink {member.name!r} -> {member.linkname!r} "
                            "escapes destination"
                        )

                safe_members.append(member)

            tf.extractall(path=dest_root, members=safe_members, filter="data")
            _verify_extracted_symlinks(dest_root)
    except UnsafeArchiveError:
        raise
    except tarfile.FilterError as exc:
        raise UnsafeArchiveError(f"Tar safety filter rejected archive: {exc}") from exc
    except (tarfile.TarError, OSError) as exc:
        raise EngineInstallError(f"Failed to extract archive {archive_path}: {exc}") from exc

    return dest_root


def parse_ldd_missing(output: str) -> list[str]:
    """Extract missing shared library sonames (`libfoo.so.X => not found`) from `ldd` output."""
    missing: list[str] = []
    seen: set[str] = set()
    for line in output.splitlines():
        match = _LDD_MISSING_RE.match(line)
        if match:
            lib = match.group(1)
            if lib not in seen:
                seen.add(lib)
                missing.append(lib)
    return missing


def detect_spice_openssl_mismatch(ldd_output: str) -> bool:
    """Return True if `ldd` output for libspice-server reports missing OpenSSL/transitive libs."""
    if not isinstance(ldd_output, str) or not ldd_output:
        return False
    missing = parse_ldd_missing(ldd_output)
    return bool(missing)


def _parse_ldconfig_spice_path(output: str, *, machine: str | None = None) -> Path | None:
    """Resolve native 64-bit libspice-server.so path from `ldconfig -p` output."""
    arch = (machine if machine is not None else platform.machine()).strip().lower()
    required_abi = _MACHINE_ABI_QUALIFIER.get(arch)

    for line in output.splitlines():
        if "=>" not in line:
            continue
        left, right = line.split("=>", 1)
        lib_path = right.strip()
        if not lib_path or "/lib32/" in lib_path or "/i386-linux-gnu/" in lib_path:
            continue

        match = _LDCONFIG_LEFT_RE.match(left)
        if not match:
            continue
        soname = match.group(1)
        if soname != "libspice-server.so" and not soname.startswith("libspice-server.so."):
            continue
        abi_tokens = {token.strip().lower() for token in match.group(2).split(",")}
        if required_abi is not None and required_abi not in abi_tokens:
            continue
        return Path(lib_path)
    return None


def _find_spice_library() -> Path | None:
    ldconfig_bin = shutil.which("ldconfig")
    if ldconfig_bin is None:
        for fallback in _LDCONFIG_FALLBACK_PATHS:
            try:
                if fallback.is_file():
                    ldconfig_bin = str(fallback)
                    break
            except OSError:
                continue

    if ldconfig_bin is not None:
        try:
            proc = subprocess.run(
                [ldconfig_bin, "-p"],
                capture_output=True,
                text=True,
                env={**os.environ, "LC_ALL": "C"},
                timeout=15,
                check=False,
            )
            if proc.returncode == 0:
                resolved = _parse_ldconfig_spice_path(proc.stdout)
                if resolved is not None:
                    try:
                        if resolved.is_file():
                            return resolved
                    except OSError:
                        pass
        except (OSError, subprocess.TimeoutExpired):
            pass

    for candidate in _SPICE_LIB_CANDIDATES:
        try:
            if candidate.is_file():
                return candidate
        except OSError:
            continue
    return None


def should_disable_spice_for_source_build() -> bool:
    """Probe host libspice-server.so with `LC_ALL=C ldd` for missing transitive libraries."""
    ldd_bin = shutil.which("ldd")
    if ldd_bin is None:
        return False

    target = _find_spice_library()
    if target is None:
        return False

    try:
        proc = subprocess.run(
            [ldd_bin, "--", str(target)],
            capture_output=True,
            text=True,
            env={**os.environ, "LC_ALL": "C"},
            timeout=15,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False

    if proc.returncode != 0:
        return False
    return detect_spice_openssl_mismatch(f"{proc.stdout}\n{proc.stderr}")


def _trailing_backslash_count(text: str) -> int:
    """Count consecutive trailing backslashes at the end of ``text``."""
    count = 0
    idx = len(text) - 1
    while idx >= 0 and text[idx] == "\\":
        count += 1
        idx -= 1
    return count


def _ends_with_unescaped_separator(text: str) -> bool:
    """Return True if ``text`` ends with an unescaped bash separator."""
    if not text or text[-1] not in _BASH_UNQUOTED_SEPARATORS:
        return False
    return (_trailing_backslash_count(text[:-1]) % 2) == 0


def _append_configure_flags(configure_block: str, flags: Sequence[str]) -> str:
    """Append flags inside a bash `(...)` configure array while preserving formatting."""
    if not flags:
        return configure_block
    inner = configure_block[:-1]
    if "\n" in inner:
        before_last_nl, closing_indent = inner.rsplit("\n", 1)
        if closing_indent.strip(" \t") == "":
            flag_indent = "      "
            for line in reversed(before_last_nl.splitlines()):
                stripped = line.lstrip(" \t")
                if stripped and not stripped.startswith(("(", "#")):
                    flag_indent = line[: len(line) - len(stripped)]
                    break
            injected = "".join(f"{flag_indent}{flag}\n" for flag in flags)
            continuation_break = (
                "\n"
                if not flag_indent and (_trailing_backslash_count(before_last_nl) % 2) == 1
                else ""
            )
            return f"{before_last_nl}\n{continuation_break}{injected}{closing_indent})"
        sep = "" if _ends_with_unescaped_separator(inner) else " "
        return f"{inner}{sep}{' '.join(flags)})"
    sep = "" if inner == "(" or _ends_with_unescaped_separator(inner) else " "
    return f"{inner}{sep}{' '.join(flags)})"


def _scan_configure_block_spans(configure_block: str) -> list[tuple[int, int, str]] | None:
    """Scan standalone bash array elements inside `(...)`, returning ``(start, end, value)``."""
    if not (configure_block.startswith("(") and configure_block.endswith(")")):
        return None
    spans: list[tuple[int, int, str]] = []
    i = 1
    end = len(configure_block) - 1
    while i < end:
        ch = configure_block[i]
        if ch in _BASH_UNQUOTED_SEPARATORS:
            i += 1
            continue
        if ch == "\\" and i + 1 < end and configure_block[i + 1] == "\n":
            i += 2
            continue
        if ch == "#":
            while i < end and configure_block[i] != "\n":
                i += 1
            continue
        start = i
        buf: list[str] = []
        while i < end and configure_block[i] not in _BASH_UNQUOTED_SEPARATORS:
            cur = configure_block[i]
            if cur == "'":
                i += 1
                while i < end and configure_block[i] != "'":
                    buf.append(configure_block[i])
                    i += 1
                if i >= end:
                    return None
                i += 1
            elif cur == '"':
                i += 1
                while i < end and configure_block[i] != '"':
                    if configure_block[i] == "\\" and i + 1 < end:
                        nxt = configure_block[i + 1]
                        if nxt == "\n":
                            i += 2
                            continue
                        if nxt in ('"', "\\", "$", "`"):
                            buf.append(nxt)
                            i += 2
                            continue
                    buf.append(configure_block[i])
                    i += 1
                if i >= end:
                    return None
                i += 1
            elif cur == "\\":
                if i + 1 < end:
                    nxt = configure_block[i + 1]
                    if nxt == "\n":
                        i += 2
                        continue
                    buf.append(nxt)
                    i += 2
                else:
                    buf.append("\\")
                    i += 1
            else:
                buf.append(cur)
                i += 1
        spans.append((start, i, "".join(buf)))
    return spans


def _patch_install_ctl_disable_spice(
    script_text: str,
    *,
    host_key: str | None = "Linux/x86_64",
) -> tuple[str, bool]:
    """Patch host_key's QEMU_CONFIGURE in scripts/install-ctl.sh to disable SPICE server."""
    target_label = host_key or f"{platform.system()}/{platform.machine()}"
    match = _find_qemu_configure_block(script_text, host_key=host_key)
    if match is None:
        raise EngineInstallError(
            f"Could not locate {target_label} QEMU_CONFIGURE=(...) block in scripts/install-ctl.sh",
            hint="Upstream reims-vgpu scripts/install-ctl.sh format may have changed.",
        )

    prefix = match.group(1)
    configure_block = match.group(2)
    tokens = _tokenize_configure_block(configure_block)
    if _configure_tri_state_flag(tokens, "--disable-spice", "--enable-spice") is True:
        return script_text, False

    has_enable_spice = "--enable-spice" in tokens
    has_protocol = "--enable-spice-protocol" in tokens
    fallback_flags = (
        ["--disable-spice", "--enable-spice-protocol"]
        if (has_enable_spice and not has_protocol)
        else ["--disable-spice"]
    )

    new_block: str | None = None
    if has_enable_spice:
        spans = _scan_configure_block_spans(configure_block)
        matching_spans = (
            [(start, end) for start, end, value in spans if value == "--enable-spice"]
            if spans is not None
            else []
        )
        if matching_spans:
            pieces: list[str] = []
            cursor = 0
            for idx, (span_start, span_end) in enumerate(matching_spans):
                pieces.append(configure_block[cursor:span_start])
                if idx == 0 and not has_protocol:
                    pieces.append("--disable-spice --enable-spice-protocol")
                else:
                    pieces.append("--disable-spice")
                cursor = span_end
            pieces.append(configure_block[cursor:])
            candidate_block = "".join(pieces)
            if (
                _configure_tri_state_flag(
                    _tokenize_configure_block(candidate_block),
                    "--disable-spice",
                    "--enable-spice",
                )
                is True
            ):
                new_block = candidate_block

    if new_block is None:
        new_block = _append_configure_flags(configure_block, fallback_flags)

    patched = script_text[: match.start()] + prefix + new_block + script_text[match.end() :]
    return patched, patched != script_text


def _detect_host_ram_bytes() -> int | None:
    """Return total host RAM in bytes from /proc/meminfo, or None if unavailable."""
    try:
        with _PROC_MEMINFO.open("rb") as fh:
            raw = fh.read(_MAX_MEMINFO_BYTES).decode("utf-8", errors="replace")
        for line in raw.splitlines():
            match = _MEMTOTAL_RE.match(line.strip())
            if match:
                kb_token = match.group(1)
                if len(kb_token) > _MAX_MEMINFO_KB_DIGITS:
                    return None
                kib = int(kb_token)
                return kib * 1024 if kib > 0 else None
    except (OSError, ValueError):
        return None
    return None


def _has_unsafe_pkg_config_chars(value: str) -> bool:
    """Return True if value contains control chars or any whitespace.

    QEMU's configure writes ``${PKG_CONFIG}`` unquoted into Meson's executable array,
    so any path containing whitespace or control characters cannot be safely shared
    between the host probe and QEMU/Meson configure.
    """
    return any(ord(ch) < 0x20 or ord(ch) == 0x7F or ch.isspace() for ch in value)


def _has_path_separator(value: str) -> bool:
    return "/" in value or (os.sep != "/" and os.sep in value)


def _is_executable_file(path: str | Path) -> bool:
    try:
        return os.path.isfile(path) and os.access(path, os.X_OK)
    except (OSError, ValueError):
        return False


def _which_in_path(cmd: str, path: str | None) -> str | None:
    """Resolve a bare command name via ``shutil.which``, supporting 1-arg test stubs."""
    which_fn = shutil.which
    if path is None:
        return which_fn(cmd)
    if path == "":
        return None
    try:
        return which_fn(cmd, path=path)
    except TypeError:
        return which_fn(cmd)


def _normalize_search_path(
    raw_path: str,
    get_anchor: Callable[[], Path | None],
) -> str | None:
    """Absolutize relative (and empty/CWD) ``PATH`` entries against ``get_anchor``."""
    if not raw_path:
        return ""
    parts = raw_path.split(os.pathsep)
    normalized: list[str] = []
    for entry in parts:
        if entry and os.path.isabs(entry):
            normalized.append(entry)
            continue
        resolved_anchor = get_anchor()
        if resolved_anchor is None:
            return None
        normalized.append(str(resolved_anchor / entry) if entry else str(resolved_anchor))
    return os.pathsep.join(normalized)


def _resolve_effective_pkg_config(
    env: Mapping[str, str],
    *,
    base_dir: Path | None = None,
    require_executable_relative: bool = False,
) -> tuple[str | None, bool]:
    """Resolve the effective space-free absolute ``pkg-config`` executable for ``env``.

    Returns ``(resolved_abs_path, should_export_to_env)``. Returns ``(None, False)``
    when ``PKG_CONFIG`` (or its resolved path) is missing, non-executable, or contains
    whitespace/control characters that QEMU/Meson would split.
    """
    anchor: Path | None = None

    def _get_anchor() -> Path | None:
        nonlocal anchor
        if anchor is None:
            try:
                anchor = (base_dir if base_dir is not None else Path.cwd()).absolute()
            except OSError:
                return None
        return anchor

    raw_pkg_config = env.get("PKG_CONFIG", "")
    if raw_pkg_config:
        if _has_unsafe_pkg_config_chars(raw_pkg_config):
            return None, False
        if _has_path_separator(raw_pkg_config):
            if Path(raw_pkg_config).is_absolute():
                return raw_pkg_config, False
            resolved_anchor = _get_anchor()
            if resolved_anchor is None:
                return None, False
            candidate = resolved_anchor / raw_pkg_config
            candidate_str = str(candidate)
            if _has_unsafe_pkg_config_chars(candidate_str):
                return None, False
            if require_executable_relative and not _is_executable_file(candidate):
                return None, False
            return candidate_str, True
        cmd = raw_pkg_config
    else:
        cmd = "pkg-config"

    if "PATH" in env:
        search_path = _normalize_search_path(env["PATH"], _get_anchor)
        if not search_path:
            return None, False
    else:
        search_path = os.defpath

    resolved = _which_in_path(cmd, search_path)
    if not resolved:
        return None, False
    if not os.path.isabs(resolved):
        resolved_anchor = _get_anchor()
        if resolved_anchor is None:
            return None, False
        resolved = str(resolved_anchor / resolved)
    if _has_unsafe_pkg_config_chars(resolved):
        return None, False
    return resolved, True


def _normalize_pkg_config_env(
    env: dict[str, str],
    *,
    base_dir: Path | None = None,
) -> None:
    """Resolve space-free PKG_CONFIG and absolutize PKG_CONFIG_PATH/PKG_CONFIG_LIBDIR."""
    resolved_pkg_config, should_export = _resolve_effective_pkg_config(
        env,
        base_dir=base_dir,
        require_executable_relative=True,
    )
    if resolved_pkg_config is not None and should_export:
        env["PKG_CONFIG"] = resolved_pkg_config

    anchor: Path | None = None

    def _get_anchor() -> Path | None:
        nonlocal anchor
        if anchor is None:
            try:
                anchor = (base_dir if base_dir is not None else Path.cwd()).absolute()
            except OSError:
                return None
        return anchor

    for var_name in ("PKG_CONFIG_PATH", "PKG_CONFIG_LIBDIR"):
        raw = env.get(var_name)
        if not raw:
            continue
        parts = raw.split(os.pathsep)
        changed = False
        normalized: list[str] = []
        for entry in parts:
            if not entry or os.path.isabs(entry):
                normalized.append(entry)
                continue
            resolved_anchor = _get_anchor()
            if resolved_anchor is None:
                return
            normalized.append(str(resolved_anchor / entry))
            changed = True
        if changed:
            env[var_name] = os.pathsep.join(normalized)


def _pkg_config_exists(
    pkg: str,
    *,
    min_version: str | None = None,
    env: Mapping[str, str] | None = None,
) -> bool:
    """Return True if ``${PKG_CONFIG:-pkg-config}`` confirms ``pkg`` (>= ``min_version``) exists."""
    if not isinstance(pkg, str) or not _PKG_CONFIG_NAME_RE.match(pkg):
        return False
    if min_version is not None:
        if not isinstance(min_version, str) or not _PKG_CONFIG_VERSION_RE.match(min_version):
            return False
        probe_flag = f"--atleast-version={min_version}"
    else:
        probe_flag = "--exists"
    probe_env = dict(os.environ if env is None else env)
    probe_env["LC_ALL"] = "C"
    pkg_config, _ = _resolve_effective_pkg_config(probe_env)
    if pkg_config is None:
        return False
    try:
        proc = subprocess.run(
            [pkg_config, probe_flag, "--", pkg],
            capture_output=True,
            text=True,
            env=probe_env,
            timeout=10,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return proc.returncode == 0


def _tokenize_configure_block(configure_block: str) -> list[str]:
    """Tokenize the interior of a bash `QEMU_CONFIGURE=(...)` array."""
    wrapped = (
        configure_block
        if configure_block.startswith("(") and configure_block.endswith(")")
        else f"({configure_block})"
    )
    spans = _scan_configure_block_spans(wrapped)
    if spans is not None:
        return [value for _, _, value in spans]

    body = wrapped[1:-1]
    try:
        return shlex.split(body, comments=True, posix=True)
    except ValueError:
        tokens: list[str] = []
        for line in body.splitlines():
            stripped = line.split("#", 1)[0].strip()
            if not stripped:
                continue
            for part in stripped.split():
                cleaned = part.strip("'\"")
                if cleaned:
                    tokens.append(cleaned)
        return tokens


def _configure_tri_state_flag(
    tokens: Sequence[str],
    enable_flag: str,
    disable_flag: str,
) -> bool | None:
    """Return True if enable_flag wins, False if disable_flag wins, or None if neither is set."""
    state: bool | None = None
    for tok in tokens:
        if tok == enable_flag:
            state = True
        elif tok == disable_flag:
            state = False
    return state


def _configure_has_march(tokens: Sequence[str], *, native_only: bool = False) -> bool:
    """Return True if configure tokens specify `-march=...` (or last `-march=` is `native`)."""
    last_march: str | None = None
    idx = 0
    while idx < len(tokens):
        tok = tokens[idx]
        if tok.startswith("--extra-cflags="):
            for match in _MARCH_FLAG_RE.finditer(tok.split("=", 1)[1]):
                last_march = match.group(1)
        elif tok == "--extra-cflags" and idx + 1 < len(tokens):
            idx += 1
            for match in _MARCH_FLAG_RE.finditer(tokens[idx]):
                last_march = match.group(1)
        else:
            for match in _MARCH_FLAG_RE.finditer(tok):
                last_march = match.group(1)
        idx += 1
    if native_only:
        return last_march == "native"
    return last_march is not None


def _detect_install_ctl_host_key() -> str | None:
    """Map the current build host (OS, arch) to its scripts/install-ctl.sh case label."""
    system = platform.system()
    machine = platform.machine().lower()
    if system == "Linux":
        if machine in ("x86_64", "amd64"):
            return "Linux/x86_64"
        if machine in ("aarch64", "arm64"):
            return "Linux/aarch64"
    elif system == "Darwin" and machine in ("arm64", "aarch64"):
        return "Darwin/arm64"
    return None


def _find_qemu_configure_block(
    script_text: str,
    host_key: str | None = "Linux/x86_64",
) -> re.Match[str] | None:
    """Locate the QEMU_CONFIGURE=(...) block for host_key in scripts/install-ctl.sh."""
    if not host_key:
        return None
    if host_key == "Linux/x86_64":
        return _LINUX_X64_CASE_RE.search(script_text)
    pattern = re.compile(
        rf"(^[ \t]*{re.escape(host_key)}\){_CASE_ARM_BODY_RE}^[ \t]*QEMU_CONFIGURE=)(\([^)]*\))",
        flags=re.DOTALL | re.MULTILINE,
    )
    return pattern.search(script_text)


def _patch_install_ctl_perf_flags(
    script_text: str,
    *,
    disable_qom_cast_debug: bool = True,
    enable_io_uring: bool = False,
    native_march: bool = False,
    host_key: str | None = "Linux/x86_64",
) -> tuple[str, bool]:
    """Inject missing performance configure flags into the host's QEMU_CONFIGURE=(...)."""
    if not isinstance(disable_qom_cast_debug, bool):
        raise EngineInstallError(
            f"disable_qom_cast_debug must be a bool, got {disable_qom_cast_debug!r}"
        )
    if not isinstance(enable_io_uring, bool):
        raise EngineInstallError(f"enable_io_uring must be a bool, got {enable_io_uring!r}")
    if not isinstance(native_march, bool):
        raise EngineInstallError(f"native_march must be a bool, got {native_march!r}")

    if not (disable_qom_cast_debug or enable_io_uring or native_march):
        return script_text, False

    match = _find_qemu_configure_block(script_text, host_key=host_key)
    if match is None:
        return script_text, False

    prefix = match.group(1)
    configure_block = match.group(2)
    tokens = _tokenize_configure_block(configure_block)

    missing_flags: list[str] = []
    if (
        disable_qom_cast_debug
        and _configure_tri_state_flag(
            tokens,
            "--disable-qom-cast-debug",
            "--enable-qom-cast-debug",
        )
        is not True
    ):
        missing_flags.append("--disable-qom-cast-debug")
    if (
        enable_io_uring
        and _configure_tri_state_flag(
            tokens,
            "--enable-linux-io-uring",
            "--disable-linux-io-uring",
        )
        is not True
    ):
        missing_flags.append("--enable-linux-io-uring")
    if native_march and not _configure_has_march(tokens):
        # Never inject -O3 or --enable-lto: empirical Zen 3 benchmarks showed L1i bloat
        # slows ARM64 TCG boot by +4.7% and QMP latency by +35%.
        missing_flags.append("'--extra-cflags=-march=native'")

    if not missing_flags:
        return script_text, False

    new_block = _append_configure_flags(configure_block, missing_flags)
    patched = script_text[: match.start()] + prefix + new_block + script_text[match.end() :]
    return patched, patched != script_text


def _patch_reims_ctl_tcg_tb_size(
    host_rs_text: str,
    tb_size_mb: int = _DEFAULT_TCG_TB_SIZE_MB,
) -> tuple[str, bool]:
    """Patch crates/reims-ctl/src/host.rs to raise VmappleArm64 TCG TB cache size."""
    if (
        isinstance(tb_size_mb, bool)
        or not isinstance(tb_size_mb, int)
        or not (64 <= tb_size_mb <= 16384)
    ):
        display = (
            f"<int ({tb_size_mb.bit_length()} bits)>"
            if isinstance(tb_size_mb, int)
            and not isinstance(tb_size_mb, bool)
            and tb_size_mb.bit_length() > 1024
            else repr(tb_size_mb)
        )
        raise EngineInstallError(
            f"tb_size_mb must be an integer between 64 and 16384, got {display}"
        )
    replacement = f'(Profile::VmappleArm64, "tcg") => "tcg,thread=multi,tb-size={tb_size_mb}",'
    if replacement in host_rs_text or _HOST_RS_VMAPPLE_TCG_LINE not in host_rs_text:
        return host_rs_text, False
    patched = host_rs_text.replace(_HOST_RS_VMAPPLE_TCG_LINE, replacement, 1)
    return patched, patched != host_rs_text


@dataclass(frozen=True)
class QemuRsPatchResult:
    """Result of patching crates/reims-ctl/src/qemu.rs for storage & legacy HDA tuning."""

    patched_text: str
    changed: bool
    qemu_storage_tuned: bool
    virtio_io_uring_patched: bool
    vmapple_iothread_patched: bool
    legacy_hda_gated: bool


def _apply_exact_qemu_rs_block(
    text: str,
    original: str,
    target: str,
    *,
    label: str,
) -> tuple[str, bool]:
    """Replace an exact anchor block once, or confirm the exact target is already present."""
    orig_hits = text.count(original)
    if orig_hits == 1:
        return text.replace(original, target, 1), True
    if orig_hits == 0:
        target_hits = text.count(target)
        if target_hits == 1:
            return text, False
    raise EngineInstallError(
        f"Could not uniquely locate {label} anchor in crates/reims-ctl/src/qemu.rs "
        f"(found {orig_hits} match(es))",
        hint=(
            "Upstream reims-vgpu crates/reims-ctl/src/qemu.rs format may have changed; "
            "re-run with --no-optimize-tcg."
        ),
    )


def _patch_reims_ctl_qemu_rs(
    qemu_rs_text: str,
    *,
    io_uring_enabled: bool = False,
) -> QemuRsPatchResult:
    """Patch crates/reims-ctl/src/qemu.rs for virtio multiqueue/io_uring, vmapple iothread, HDA."""
    if not isinstance(io_uring_enabled, bool):
        raise EngineInstallError(f"io_uring_enabled must be a bool, got {io_uring_enabled!r}")

    virtio_target = (
        _QEMU_RS_VIRTIO_PATCHED_URING if io_uring_enabled else _QEMU_RS_VIRTIO_PATCHED_NO_URING
    )
    vmapple_target = (
        _QEMU_RS_VMAPPLE_PATCHED_URING if io_uring_enabled else _QEMU_RS_VMAPPLE_PATCHED_NO_URING
    )

    working = qemu_rs_text
    working, virtio_changed = _apply_exact_qemu_rs_block(
        working,
        _QEMU_RS_VIRTIO_BLOCK,
        virtio_target,
        label="q35 DiskController::Virtio",
    )
    working, vmapple_changed = _apply_exact_qemu_rs_block(
        working,
        _QEMU_RS_VMAPPLE_BLOCK,
        vmapple_target,
        label="vmapple root block device",
    )
    working, hda_changed = _apply_exact_qemu_rs_block(
        working,
        _QEMU_RS_LEGACY_HDA_BLOCK,
        _QEMU_RS_LEGACY_HDA_PATCHED,
        label="q35 legacy HDA audio",
    )
    changed = virtio_changed or vmapple_changed or hda_changed
    return QemuRsPatchResult(
        patched_text=working,
        changed=changed,
        qemu_storage_tuned=True,
        virtio_io_uring_patched=io_uring_enabled,
        vmapple_iothread_patched=True,
        legacy_hda_gated=True,
    )


def _append_native_rustflags(existing: str | None) -> str:
    """Append `-C target-cpu=native` to RUSTFLAGS unless target-cpu is already set."""
    raw = (existing or "").strip()
    if _RUSTFLAGS_TARGET_CPU_RE.search(raw):
        return raw
    return f"{raw} -C target-cpu=native".strip()


def _encoded_rustflags_has_target_cpu(tokens: Sequence[str]) -> bool:
    for idx, tok in enumerate(tokens):
        if tok.startswith(_COMBINED_TARGET_CPU_PREFIXES):
            return True
        if (
            tok in ("-C", "--codegen")
            and idx + 1 < len(tokens)
            and tokens[idx + 1].startswith(_TARGET_CPU_PREFIXES)
        ):
            return True
    return False


def _extract_target_cpu_from_tokens(tokens: Sequence[str]) -> str | None:
    """Return the effective rustc target-cpu value from a flag token sequence, or None."""
    last_cpu: str | None = None
    for idx, tok in enumerate(tokens):
        matched_prefix = next(
            (prefix for prefix in _COMBINED_TARGET_CPU_PREFIXES if tok.startswith(prefix)),
            None,
        )
        if matched_prefix is not None:
            last_cpu = tok[len(matched_prefix) :]
        elif tok in ("-C", "--codegen") and idx + 1 < len(tokens):
            nxt = tokens[idx + 1]
            for prefix in _TARGET_CPU_PREFIXES:
                if nxt.startswith(prefix):
                    last_cpu = nxt[len(prefix) :]
                    break
    return last_cpu


def _derive_native_cpu(
    qemu_native_march: bool | None,
    rust_native_cpu: bool | None,
) -> bool | None:
    """Derive aggregate native_cpu from component flags without contradicting partial states."""
    if qemu_native_march is True and rust_native_cpu is True:
        return True
    if qemu_native_march is False or rust_native_cpu is False:
        return False
    return None


def _rust_env_targets_native_cpu(env: Mapping[str, str]) -> bool | None:
    """Return True/False if Cargo env flags deterministically control target-cpu, else None.

    Cargo ignores ``RUSTFLAGS`` and ``.cargo/config.toml`` whenever
    ``CARGO_ENCODED_RUSTFLAGS`` is present (even if empty). A non-empty ``RUSTFLAGS`` also
    overrides config files. When neither overrides config, Cargo may still read
    ``[build].rustflags`` from config, so return ``None`` (unknown).
    """
    if "CARGO_ENCODED_RUSTFLAGS" in env:
        encoded = env["CARGO_ENCODED_RUSTFLAGS"]
        tokens = encoded.split("\x1f") if encoded else []
        return _extract_target_cpu_from_tokens(tokens) == "native"
    rustflags = env.get("RUSTFLAGS")
    if rustflags is not None and rustflags.strip():
        return _extract_target_cpu_from_tokens(rustflags.split()) == "native"
    return None


def _append_native_encoded_rustflags(existing: str) -> str:
    """Append `-C\\x1ftarget-cpu=native` to CARGO_ENCODED_RUSTFLAGS unless target-cpu is set."""
    if not existing:
        return "-C\x1ftarget-cpu=native"
    tokens = existing.split("\x1f")
    if _encoded_rustflags_has_target_cpu(tokens):
        return existing
    return f"{existing}\x1f-C\x1ftarget-cpu=native"


@contextlib.contextmanager
def _acquire_dir_lock(
    lock_dir: Path,
    lock_name: str,
    *,
    reject_dir_symlink: bool,
    optional_dir: bool,
) -> Iterator[None]:
    """Acquire an exclusive non-blocking advisory lock file inside ``lock_dir``."""
    lock_path = lock_dir / lock_name
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0)
    if reject_dir_symlink:
        dir_flags |= getattr(os, "O_NOFOLLOW", 0)
    lock_flags = (
        os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    )
    dir_fd = -1
    fd = -1
    acquired = False
    try:
        try:
            dir_fd = os.open(lock_dir, dir_flags)
        except OSError as exc:
            if reject_dir_symlink:
                is_symlink = False
                if exc.errno == errno.ENOTDIR:
                    with contextlib.suppress(OSError):
                        is_symlink = lock_dir.is_symlink()
                if exc.errno == errno.ELOOP or is_symlink:
                    raise EngineInstallError(
                        f"Refusing symlinked engine directory: {lock_dir}",
                        hint="Use a regular directory for SIMBOX_HOME/engine.",
                    ) from exc
            if optional_dir:
                logger.debug("Skipping optional source install lock for %s: %s", lock_dir, exc)
            else:
                raise EngineInstallError(
                    f"Failed to open engine directory {lock_dir} for lock: {exc}",
                    hint="Verify permissions and ensure SIMBOX_HOME/engine is a regular directory.",
                ) from exc

        if dir_fd >= 0:
            try:
                fd = os.open(lock_name, lock_flags, 0o600, dir_fd=dir_fd)
            except OSError as exc:
                if optional_dir and exc.errno not in (errno.ELOOP, errno.EISDIR):
                    logger.debug(
                        "Skipping optional source install lock file %s: %s", lock_path, exc
                    )
                else:
                    raise EngineInstallError(
                        f"Failed to acquire engine source install lock {lock_path}: {exc}",
                        hint=(
                            "Verify permissions and ensure the lock path is not a symlink "
                            "or directory."
                        ),
                    ) from exc
            finally:
                os.close(dir_fd)
                dir_fd = -1

        if fd >= 0:
            try:
                st = os.fstat(fd)
            except OSError as exc:
                raise EngineInstallError(
                    f"Failed to acquire engine source install lock {lock_path}: {exc}",
                    hint="Verify permissions and ensure the lock path is not a symlink.",
                ) from exc
            if not stat.S_ISREG(st.st_mode):
                raise EngineInstallError(
                    f"Refusing non-regular engine source install lock file: {lock_path}",
                    hint="Remove the unexpected non-regular lock file and retry.",
                )
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as exc:
                if isinstance(exc, BlockingIOError) or exc.errno in (
                    errno.EAGAIN,
                    errno.EWOULDBLOCK,
                ):
                    raise EngineInstallError(
                        f"Another engine source install is already in progress ({lock_path})",
                        hint="Wait for the concurrent 'simbox engine install --from-source' "
                        "to finish and retry.",
                    ) from exc
                raise EngineInstallError(
                    f"Failed to acquire engine source install lock {lock_path}: {exc}",
                    hint="Verify filesystem lock support and permissions.",
                ) from exc
            acquired = True
    except BaseException:
        if dir_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(dir_fd)
        if fd >= 0:
            with contextlib.suppress(OSError):
                os.close(fd)
        raise

    try:
        yield
    finally:
        if acquired:
            with contextlib.suppress(OSError):
                fcntl.flock(fd, fcntl.LOCK_UN)
        if fd >= 0:
            with contextlib.suppress(OSError):
                os.close(fd)


@contextlib.contextmanager
def _source_install_locks(
    paths: SimboxPaths,
    lock_dirs: Sequence[Path] = (),
) -> Iterator[None]:
    """Acquire exclusive non-blocking locks on engine_dir and shared output dirs in sorted order."""
    engine_dir = paths.engine_dir
    try:
        engine_key = (
            str(engine_dir.absolute()) if engine_dir.is_symlink() else str(engine_dir.resolve())
        )
    except (OSError, RuntimeError, ValueError):
        engine_key = str(engine_dir.absolute())

    targets_by_key: dict[tuple[str, str], tuple[Path, str, bool, bool]] = {
        (engine_key, _SOURCE_INSTALL_LOCK_NAME): (
            engine_dir,
            _SOURCE_INSTALL_LOCK_NAME,
            True,
            False,
        ),
    }

    for extra_dir in lock_dirs:
        try:
            lock_root = extra_dir.resolve(strict=False)
            lock_root.mkdir(parents=True, exist_ok=True)
            resolved_extra = lock_root.resolve()
        except (OSError, RuntimeError, ValueError) as exc:
            logger.debug("Skipping unavailable source install lock root %s: %s", extra_dir, exc)
            continue
        extra_key = (str(resolved_extra), _SHARED_SOURCE_INSTALL_LOCK_NAME)
        if extra_key not in targets_by_key:
            targets_by_key[extra_key] = (
                resolved_extra,
                _SHARED_SOURCE_INSTALL_LOCK_NAME,
                False,
                True,
            )

    ordered_targets = sorted(targets_by_key.items(), key=lambda item: item[0])
    with contextlib.ExitStack() as stack:
        for _, (target_dir, lock_name, reject_dir_symlink, optional_dir) in ordered_targets:
            stack.enter_context(
                _acquire_dir_lock(
                    target_dir,
                    lock_name,
                    reject_dir_symlink=reject_dir_symlink,
                    optional_dir=optional_dir,
                )
            )
        yield


@contextlib.contextmanager
def _source_install_lock(paths: SimboxPaths) -> Iterator[None]:
    """Acquire an exclusive non-blocking lock serializing concurrent source installs."""
    with _source_install_locks(paths):
        yield


def _read_repo_source_text(
    path: Path,
    src_dir: Path,
    *,
    max_bytes: int = _MAX_SOURCE_PATCH_FILE_BYTES,
) -> tuple[str, int]:
    """Read a regular, non-symlinked text file strictly contained inside src_dir.

    Returns ``(text, orig_mode)`` where ``orig_mode`` is ``stat.S_IMODE(st.st_mode)``.
    """
    if path.is_symlink():
        raise EngineInstallError(
            f"Refusing to read or patch symlinked source file: {path}",
            hint="Verify the reims-vgpu source checkout has not been tampered with.",
        )

    try:
        rel_parts = path.relative_to(src_dir).parts
    except ValueError as exc:
        raise EngineInstallError(f"Source file {path} is not inside checkout {src_dir}") from exc

    cur = src_dir
    for part in rel_parts[:-1]:
        cur = cur / part
        if cur.is_symlink():
            raise EngineInstallError(
                f"Refusing symlinked directory in source checkout: {cur}",
                hint="Verify no parent directories inside the source checkout are symlinks.",
            )

    try:
        resolved_root = src_dir.resolve()
        resolved_path = path.resolve()
    except OSError as exc:
        raise EngineInstallError(f"Cannot resolve source file {path}: {exc}") from exc

    if not resolved_path.is_relative_to(resolved_root):
        raise EngineInstallError(
            f"Refusing source file escaping checkout {resolved_root}: {path}",
            hint="Verify no parent directories inside the source checkout are symlinks.",
        )

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise EngineInstallError(
            f"Failed to read {path}: {exc}",
            hint="Check read permissions on the cloned reims-vgpu source directory.",
        ) from exc

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise EngineInstallError(f"Refusing non-regular source file: {path}")
        orig_mode = stat.S_IMODE(st.st_mode)
        with os.fdopen(fd, "rb") as handle:
            fd = -1
            data = handle.read(max_bytes + 1)
    except EngineInstallError:
        raise
    except OSError as exc:
        raise EngineInstallError(
            f"Failed to read {path}: {exc}",
            hint="Check read permissions on the cloned reims-vgpu source directory.",
        ) from exc
    finally:
        if fd >= 0:
            os.close(fd)

    if len(data) > max_bytes:
        raise EngineInstallError(
            f"Source file {path} exceeds maximum readable size ({max_bytes} bytes)"
        )
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise EngineInstallError(
            f"Failed to read {path}: {exc}",
            hint="Verify the cloned reims-vgpu checkout is intact.",
        ) from exc
    return text, orig_mode


def _load_manifest_file(manifest_path: Path) -> tuple[Path | None, dict[str, Any]]:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = -1
    try:
        fd = os.open(manifest_path, flags)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, {}
        with os.fdopen(fd, "rb") as handle:
            fd = -1
            raw = handle.read(_MAX_MANIFEST_BYTES + 1)
    except OSError:
        return None, {}
    finally:
        if fd >= 0:
            with contextlib.suppress(OSError):
                os.close(fd)

    if len(raw) > _MAX_MANIFEST_BYTES:
        return manifest_path, {}

    try:
        data = json.loads(raw.decode("utf-8"))
        if isinstance(data, dict):
            return manifest_path, data
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError, RecursionError):
        pass
    return manifest_path, {}


def _hash_regular_file_sha256(
    path: Path,
    *,
    max_bytes: int = _MAX_BINARY_HASH_BYTES,
) -> str | None:
    """Compute SHA-256 of a regular file without blocking on FIFOs or device nodes."""
    flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    fd = -1
    try:
        fd = os.open(path, flags)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_size > max_bytes:
            return None
        hasher = hashlib.sha256()
        total = 0
        with os.fdopen(fd, "rb") as handle:
            fd = -1
            while True:
                chunk = handle.read(_BINARY_HASH_CHUNK_SIZE)
                if not chunk:
                    break
                total += len(chunk)
                if total > max_bytes:
                    return None
                hasher.update(chunk)
        return hasher.hexdigest()
    except OSError:
        return None
    finally:
        if fd >= 0:
            with contextlib.suppress(OSError):
                os.close(fd)


def _resolve_cargo_install_root(env: Mapping[str, str], src_dir: Path) -> Path | None:
    """Resolve Cargo's install root matching scripts/install-ctl.sh precedence.

    Mirrors ``${CARGO_INSTALL_ROOT:-${CARGO_HOME:-$HOME/.cargo}}``. Relative paths
    are anchored to ``src_dir.absolute()`` (the installer script's working directory)
    so the resolved path is always absolute and idempotent.
    """
    install_root = env.get("CARGO_INSTALL_ROOT") or env.get("CARGO_HOME")
    if install_root:
        base = Path(install_root)
        if not base.is_absolute():
            base = src_dir.absolute() / base
        return base
    home_dir = env.get("HOME")
    if home_dir:
        base = Path(home_dir)
        if not base.is_absolute():
            base = src_dir.absolute() / base
    else:
        try:
            base = Path.home()
        except (RuntimeError, OSError):
            return None
    return base / ".cargo"


def _resolve_source_installed_reims_ctl(env: Mapping[str, str], src_dir: Path) -> Path | None:
    """Return the exact reims-ctl binary path installed by scripts/install-ctl.sh.

    Mirrors upstream ``scripts/install-ctl.sh``:
    ``BIN="${CARGO_INSTALL_ROOT:-${CARGO_HOME:-$HOME/.cargo}}/bin/reims-ctl"``.
    Neither Cargo nor Bash tilde-expands these env values, and relative paths
    are resolved against ``src_dir`` (the script's working directory).
    """
    install_root = _resolve_cargo_install_root(env, src_dir)
    if install_root is None:
        return None
    return install_root / "bin" / "reims-ctl"


def _resolve_cargo_target_dir(env: Mapping[str, str], src_dir: Path) -> Path | None:
    """Return an explicit ``CARGO_TARGET_DIR`` anchored to ``src_dir`` when relative."""
    raw_target = env.get("CARGO_TARGET_DIR", "")
    if not raw_target or "\x00" in raw_target:
        return None
    target_path = Path(raw_target)
    if not target_path.is_absolute():
        target_path = src_dir.absolute() / target_path
    return target_path


def _resolve_source_installed_qemu_data_root(
    env: Mapping[str, str],
    src_dir: Path | None = None,
) -> Path | None:
    """Return the reims-ctl data root that scripts/install-ctl.sh installs QEMU into."""
    env_home = env.get("HOME")
    home_path: Path | None
    if env_home:
        home_path = Path(env_home)
        if src_dir is not None and not home_path.is_absolute():
            home_path = src_dir.absolute() / home_path
    else:
        try:
            home_path = Path.home()
        except (RuntimeError, OSError):
            home_path = None

    env_xdg = env.get(XDG_DATA_HOME_ENV, "")
    xdg_base: Path | None
    if env_xdg.startswith("/"):
        xdg_base = Path(env_xdg)
    elif home_path is not None:
        xdg_base = home_path / ".local" / "share"
    else:
        xdg_base = None

    if xdg_base is None:
        return None
    return xdg_base / "reims-ctl"


def _resolve_source_installed_qemu_cache_root(
    env: Mapping[str, str],
    src_dir: Path | None = None,
) -> Path | None:
    """Return the reims-ctl cache root that scripts/install-ctl.sh builds QEMU inside."""
    env_xdg_cache = env.get("XDG_CACHE_HOME", "")
    if env_xdg_cache.startswith("/"):
        return Path(env_xdg_cache) / "reims-ctl"

    env_home = env.get("HOME")
    home_path: Path | None
    if env_home:
        home_path = Path(env_home)
        if src_dir is not None and not home_path.is_absolute():
            home_path = src_dir.absolute() / home_path
    else:
        try:
            home_path = Path.home()
        except (RuntimeError, OSError):
            home_path = None

    if home_path is None:
        return None
    return home_path / ".cache" / "reims-ctl"


def _resolve_source_installed_qemu_binary(
    arch: str,
    env: Mapping[str, str],
    src_dir: Path | None = None,
) -> Path | None:
    """Locate the QEMU binary installed by scripts/install-ctl.sh for ``arch``.

    Mirrors upstream ``scripts/install-ctl.sh``, which installs QEMU strictly under
    ``$XDG_DATA_HOME/reims-ctl/qemu/current/bin`` when ``XDG_DATA_HOME`` is an
    absolute path (starting with ``/``), otherwise
    ``$HOME/.local/share/reims-ctl/qemu/current/bin``. Intentionally ignores
    ``REIMS_CTL_DATA_DIR`` because ``scripts/install-ctl.sh`` never writes there.
    """
    binary_name = f"qemu-system-{arch}"
    data_root = _resolve_source_installed_qemu_data_root(env, src_dir)
    if data_root is None:
        return None

    candidate = data_root / "qemu" / "current" / "bin" / binary_name
    try:
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return candidate
    except (OSError, ValueError):
        return None
    return None


def _verify_source_manifest_binaries(
    manifest: Mapping[str, Any],
    discovered: Mapping[str, Path | None],
) -> tuple[bool, bool, bool]:
    """Verify source manifest binary SHA-256 digests.

    Returns ``(manifest_ok, qemu_ok, qemu_aarch64_ok)``.

    Legacy manifests without ``binary_sha256`` remain backward-compatible ``(True, True, True)``.
    Otherwise, ``reims_ctl`` must match to attach the manifest at all, at least one
    recorded QEMU binary digest (with all recorded QEMU digests matching) is required
    before trusting QEMU-specific build metadata, and ``qemu_aarch64`` itself must be
    recorded and verified before trusting ARM64 TCG metadata (``tcg_tb_size_mb``).
    """
    if "binary_sha256" not in manifest:
        return True, True, True
    raw_hashes = manifest["binary_sha256"]
    if not isinstance(raw_hashes, dict) or not raw_hashes or "reims_ctl" not in raw_hashes:
        return False, False, False
    for key, expected_hash in raw_hashes.items():
        if not isinstance(key, str) or key not in discovered:
            return False, False, False
        if not isinstance(expected_hash, str) or not _HEX64_RE.match(expected_hash):
            return False, False, False

    ctl_path = discovered.get("reims_ctl")
    if ctl_path is None:
        return False, False, False
    actual_ctl_hash = _hash_regular_file_sha256(ctl_path)
    if actual_ctl_hash is None or not hmac.compare_digest(
        actual_ctl_hash, raw_hashes["reims_ctl"].lower()
    ):
        return False, False, False

    qemu_keys = [k for k in ("qemu_x86_64", "qemu_aarch64") if k in raw_hashes]
    if not qemu_keys:
        return True, False, False

    for qkey in qemu_keys:
        qpath = discovered.get(qkey)
        if qpath is None:
            return True, False, False
        actual_qhash = _hash_regular_file_sha256(qpath)
        if actual_qhash is None or not hmac.compare_digest(actual_qhash, raw_hashes[qkey].lower()):
            return True, False, False
    return True, True, ("qemu_aarch64" in raw_hashes)


def _load_manifest(engine_root: Path | None) -> tuple[Path | None, dict[str, Any]]:
    if engine_root is None:
        return None, {}
    return _load_manifest_file(engine_root / "engine-manifest.json")


def _source_manifest_path(paths: SimboxPaths) -> Path:
    return paths.engine_dir / "source-manifest.json"


def get_engine_status(paths: SimboxPaths) -> EngineStatus:
    """Inspect installed reims-vgpu binaries, QEMU executables, and manifest metadata."""
    reims_ctl = find_reims_ctl(paths)
    qemu_x64 = find_qemu_binary("x86_64", paths)
    qemu_arm64 = find_qemu_binary("aarch64", paths)
    tools = {name: find_engine_tool(name, paths) for name in _COMPANION_TOOLS}

    current_resolved: Path | None = None
    try:
        if paths.engine_current_link.exists():
            current_resolved = paths.engine_current_link.resolve()
    except (OSError, RuntimeError):
        current_resolved = None

    engine_root: Path | None = None
    reims_under_current = False
    if reims_ctl is None:
        engine_root = current_resolved
    else:
        try:
            reims_resolved = reims_ctl.resolve()
        except (OSError, RuntimeError):
            reims_resolved = reims_ctl
        if current_resolved is not None and reims_resolved.is_relative_to(current_resolved):
            engine_root = current_resolved
            reims_under_current = True
        else:
            candidate_root = reims_resolved.parent.parent
            if not is_generic_system_root(candidate_root):
                engine_root = candidate_root

    manifest_path, manifest = _load_manifest(engine_root)
    qemu_verified = True
    qemu_aarch64_verified = True
    if not manifest and reims_ctl is not None and not reims_under_current:
        src_manifest_path, src_manifest = _load_manifest_file(_source_manifest_path(paths))
        if src_manifest_path is not None and src_manifest:
            manifest_ok, src_qemu_verified, src_qemu_aarch64_verified = (
                _verify_source_manifest_binaries(
                    src_manifest,
                    {
                        "reims_ctl": reims_ctl,
                        "qemu_x86_64": qemu_x64,
                        "qemu_aarch64": qemu_arm64,
                    },
                )
            )
            if manifest_ok:
                manifest_path, manifest = src_manifest_path, src_manifest
                qemu_verified = src_qemu_verified
                qemu_aarch64_verified = src_qemu_aarch64_verified
                try:
                    if engine_root is None and paths.engine_source_dir.is_dir():
                        engine_root = paths.engine_source_dir
                except OSError:
                    pass

    raw_tb = manifest.get("tcg_tb_size_mb") if (qemu_verified and qemu_aarch64_verified) else None
    tcg_tb_size_mb = (
        raw_tb
        if (
            isinstance(raw_tb, int)
            and not isinstance(raw_tb, bool)
            and 0 < raw_tb <= _MAX_TCG_TB_SIZE_MB
        )
        else None
    )
    raw_qemu_march = manifest.get("qemu_native_march") if qemu_verified else None
    qemu_native_march = raw_qemu_march if isinstance(raw_qemu_march, bool) else None
    raw_rust_native = manifest.get("rust_native_cpu")
    rust_native_cpu = raw_rust_native if isinstance(raw_rust_native, bool) else None
    if qemu_native_march is not None or rust_native_cpu is not None:
        native_cpu = _derive_native_cpu(qemu_native_march, rust_native_cpu)
    elif qemu_verified:
        raw_native = manifest.get("native_cpu")
        native_cpu = raw_native if isinstance(raw_native, bool) else None
    else:
        native_cpu = None
    raw_qom = manifest.get("qom_cast_debug_disabled") if qemu_verified else None
    qom_cast_debug_disabled = raw_qom if isinstance(raw_qom, bool) else None
    raw_uring = manifest.get("io_uring_enabled") if qemu_verified else None
    io_uring_enabled = raw_uring if isinstance(raw_uring, bool) else None
    raw_uring_state = manifest.get("io_uring_state") if qemu_verified else None
    if not qemu_verified:
        io_uring_state: str | None = None
    elif io_uring_enabled is True:
        io_uring_state = "enabled"
    elif io_uring_enabled is False:
        io_uring_state = "disabled"
    elif (
        "io_uring_enabled" in manifest
        and raw_uring is None
        and (
            raw_uring_state == "auto"
            or ("io_uring_state" not in manifest and qom_cast_debug_disabled is not None)
        )
    ):
        io_uring_state = "auto"
    else:
        io_uring_state = None
    raw_storage_tuned = manifest.get("qemu_storage_tuned")
    qemu_storage_tuned = raw_storage_tuned if isinstance(raw_storage_tuned, bool) else None
    raw_virtio_uring = manifest.get("virtio_io_uring_patched") if qemu_verified else None
    virtio_io_uring_patched = raw_virtio_uring if isinstance(raw_virtio_uring, bool) else None
    raw_vmapple_io = manifest.get("vmapple_iothread_patched")
    vmapple_iothread_patched = raw_vmapple_io if isinstance(raw_vmapple_io, bool) else None
    raw_legacy_hda = manifest.get("legacy_hda_gated")
    legacy_hda_gated = raw_legacy_hda if isinstance(raw_legacy_hda, bool) else None

    return EngineStatus(
        installed=reims_ctl is not None,
        version=manifest.get("version"),
        tag=manifest.get("tag"),
        source=manifest.get("source"),
        engine_root=engine_root,
        reims_ctl=reims_ctl,
        qemu_x86_64=qemu_x64,
        qemu_aarch64=qemu_arm64,
        tools=tools,
        manifest_path=manifest_path,
        sha256=manifest.get("sha256"),
        installed_at=manifest.get("installed_at"),
        tcg_tb_size_mb=tcg_tb_size_mb,
        native_cpu=native_cpu,
        qemu_native_march=qemu_native_march,
        rust_native_cpu=rust_native_cpu,
        qom_cast_debug_disabled=qom_cast_debug_disabled,
        io_uring_enabled=io_uring_enabled,
        io_uring_state=io_uring_state,
        qemu_storage_tuned=qemu_storage_tuned,
        virtio_io_uring_patched=virtio_io_uring_patched,
        vmapple_iothread_patched=vmapple_iothread_patched,
        legacy_hda_gated=legacy_hda_gated,
    )


def check_engine_libs(paths: SimboxPaths) -> list[LibCheckResult]:
    """Run `ldd` on discovered engine binaries and report any missing shared libraries."""
    targets: list[tuple[str, Path | None]] = [
        ("reims-ctl", find_reims_ctl(paths)),
        ("qemu-system-x86_64", find_qemu_binary("x86_64", paths)),
        ("qemu-system-aarch64", find_qemu_binary("aarch64", paths)),
        ("reims-vgpu-compile", find_engine_tool("reims-vgpu-compile", paths)),
    ]

    ldd_bin = shutil.which("ldd")
    ldd_env = {**os.environ, "LC_ALL": "C"}
    results: list[LibCheckResult] = []
    for name, binary_path in targets:
        if binary_path is None:
            results.append(LibCheckResult(binary_name=name, binary_path=None, present=False))
            continue
        if ldd_bin is None:
            results.append(
                LibCheckResult(
                    binary_name=name,
                    binary_path=binary_path,
                    present=True,
                    error="ldd binary not found in PATH",
                )
            )
            continue

        try:
            proc = subprocess.run(
                [ldd_bin, str(binary_path)],
                capture_output=True,
                text=True,
                env=ldd_env,
                timeout=15,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            results.append(
                LibCheckResult(
                    binary_name=name,
                    binary_path=binary_path,
                    present=True,
                    error=str(exc),
                )
            )
            continue

        combined = f"{proc.stdout}\n{proc.stderr}"
        missing = tuple(parse_ldd_missing(combined))
        # Static executables make ldd exit 1 with "not a dynamic executable" — treat as clean.
        if (
            proc.returncode != 0
            and "not a dynamic executable" not in combined.lower()
            and not missing
        ):
            err_msg = (
                proc.stderr.strip() or proc.stdout.strip() or f"ldd exited with {proc.returncode}"
            )
            results.append(
                LibCheckResult(
                    binary_name=name,
                    binary_path=binary_path,
                    present=True,
                    missing_libs=missing,
                    error=err_msg,
                )
            )
        else:
            results.append(
                LibCheckResult(
                    binary_name=name,
                    binary_path=binary_path,
                    present=True,
                    missing_libs=missing,
                )
            )
    return results


def _ensure_free_disk_space(target_dir: Path, min_bytes: int) -> None:
    probe = target_dir.expanduser()
    while not probe.exists() and probe != probe.parent:
        probe = probe.parent
    usage = shutil.disk_usage(probe)
    if usage.free < min_bytes:
        free_gib = usage.free / (1024**3)
        need_gib = min_bytes / (1024**3)
        raise DiskSpaceError(
            f"Insufficient free disk space at {probe}: {free_gib:.2f} GiB free, "
            f"need at least {need_gib:.2f} GiB",
            path=probe,
            required_bytes=min_bytes,
            available_bytes=usage.free,
            hint="Free up disk space or set SIMBOX_HOME on another volume.",
        )


def _fetch_releases(
    api_url: str = REIMS_RELEASES_API,
    *,
    tag: str | None = None,
    timeout: float = 30.0,
) -> list[dict[str, Any]]:
    import http.client
    import urllib.error
    import urllib.request

    base_url = api_url.rstrip("/")
    if tag is not None:
        quoted_tag = urllib.parse.quote(tag, safe="")
        target_url = f"{base_url}/tags/{quoted_tag}"
    else:
        target_url = f"{base_url}?per_page=50" if "?" not in base_url else base_url

    _validate_https_url(target_url, allowed_hosts=_ALLOWED_API_HOSTS)
    req = urllib.request.Request(
        target_url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/vnd.github+json",
        },
    )
    opener = _build_url_opener(_ALLOWED_API_HOSTS)
    deadline = time.monotonic() + timeout
    try:
        with opener.open(req, timeout=timeout) as resp:
            raw_bytes = _read_bounded_stream(
                resp,
                max_bytes=MAX_RELEASES_JSON_BYTES,
                deadline=deadline,
                url=target_url,
            )
        payload = json.loads(raw_bytes.decode("utf-8"))
    except urllib.error.HTTPError as exc:
        if tag is not None and exc.code == 404:
            raise EngineInstallError(
                f"Release tag {tag!r} was not found in reims-vgpu releases"
            ) from exc
        raise EngineInstallError(
            f"Failed to fetch reims-vgpu releases from {target_url}: {exc}"
        ) from exc
    except EngineInstallError:
        raise
    except (
        urllib.error.URLError,
        http.client.HTTPException,
        TimeoutError,
        json.JSONDecodeError,
        UnicodeDecodeError,
        OSError,
        ValueError,
    ) as exc:
        raise EngineInstallError(
            f"Failed to fetch reims-vgpu releases from {target_url}: {exc}"
        ) from exc

    if tag is not None:
        if not isinstance(payload, dict):
            raise EngineInstallError(
                "Unexpected GitHub release-by-tag response format (expected JSON object)"
            )
        return [payload]

    if not isinstance(payload, list):
        raise EngineInstallError("Unexpected GitHub releases response format (expected JSON list)")
    return payload


def _download_to_file(
    url: str,
    dest_path: Path,
    timeout: float = 120.0,
    *,
    max_bytes: int = MAX_ARCHIVE_DOWNLOAD_BYTES,
    progress_what: str | None = None,
) -> Path:
    import http.client
    import urllib.error
    import urllib.request

    _validate_https_url(url, allowed_hosts=_ALLOWED_DOWNLOAD_HOSTS)
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    opener = _build_url_opener(_ALLOWED_DOWNLOAD_HOSTS)
    deadline = time.monotonic() + timeout
    completed = False
    try:
        with opener.open(req, timeout=timeout) as resp, dest_path.open("wb") as out:
            _read_bounded_stream(
                resp,
                max_bytes=max_bytes,
                deadline=deadline,
                url=url,
                sink=out,
                progress_what=progress_what,
            )
        completed = True
    except EngineInstallError:
        raise
    except (
        urllib.error.URLError,
        http.client.HTTPException,
        TimeoutError,
        UnicodeDecodeError,
        OSError,
        ValueError,
    ) as exc:
        raise EngineInstallError(f"Failed to download {url}: {exc}") from exc
    finally:
        if not completed:
            dest_path.unlink(missing_ok=True)
    return dest_path


def _atomic_update_symlink(link_path: Path, target: Path) -> None:
    link_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_link = link_path.parent / f".{link_path.name}.{os.getpid()}.{secrets.token_hex(4)}.tmp"
    try:
        os.symlink(target, tmp_link)
        os.replace(tmp_link, link_path)
    except OSError as exc:
        tmp_link.unlink(missing_ok=True)
        raise EngineInstallError(
            f"Failed to atomically update symlink {link_path} -> {target}: {exc}"
        ) from exc


def _remove_path_force(path: Path) -> None:
    """Remove a file, symlink (including dangling), or directory tree without raising."""
    if not os.path.lexists(path):
        return
    if path.is_symlink() or not path.is_dir():
        path.unlink(missing_ok=True)
    else:
        shutil.rmtree(path, ignore_errors=True)


def _try_atomic_dir_exchange(path_a: Path, path_b: Path) -> bool:
    """Atomically exchange two paths via Linux glibc renameat2(RENAME_EXCHANGE) if available."""
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        renameat2 = libc.renameat2
    except (OSError, AttributeError):
        return False

    renameat2.argtypes = [
        ctypes.c_int,
        ctypes.c_char_p,
        ctypes.c_int,
        ctypes.c_char_p,
        ctypes.c_uint,
    ]
    renameat2.restype = ctypes.c_int
    rc = renameat2(
        _AT_FDCWD,
        os.fsencode(path_a),
        _AT_FDCWD,
        os.fsencode(path_b),
        _RENAME_EXCHANGE,
    )
    return rc == 0


def _normalize_extracted_release(staging_dir: Path) -> Path:
    """Unwrap single top-level directory and ensure <release>/bin/reims-ctl is an executable."""
    entries = list(staging_dir.iterdir())
    if len(entries) == 1 and entries[0].is_dir() and not entries[0].is_symlink():
        root = entries[0]
    else:
        root = staging_dir

    bin_dir = root / "bin"
    if os.path.lexists(bin_dir) and (bin_dir.is_symlink() or not bin_dir.is_dir()):
        raise EngineInstallError(
            "Extracted reims-vgpu archive has a symlink or non-directory at bin/"
        )

    reims_ctl = bin_dir / "reims-ctl"
    if os.path.lexists(reims_ctl):
        if reims_ctl.is_symlink() or not reims_ctl.is_file():
            raise EngineInstallError(
                "Extracted bin/reims-ctl must be a regular executable file, not a symlink"
            )
        if not os.access(reims_ctl, os.X_OK):
            raise EngineInstallError("Extracted bin/reims-ctl is not executable")
        return root

    top_ctl = root / "reims-ctl"
    if os.path.lexists(top_ctl):
        if top_ctl.is_symlink() or not top_ctl.is_file():
            raise EngineInstallError(
                "Extracted reims-ctl must be a regular executable file, not a symlink"
            )
        if not os.access(top_ctl, os.X_OK):
            raise EngineInstallError("Extracted reims-ctl is not executable")
        bin_dir.mkdir(parents=True, exist_ok=True)
        shutil.move(str(top_ctl), str(reims_ctl))
        # Only relocate bin/ companions; never relocate reims-vgpu-compile out of qemu/bin/.
        for tool in _BIN_COMPANION_TOOLS:
            top_tool = root / tool
            if top_tool.is_file() and not top_tool.is_symlink():
                shutil.move(str(top_tool), str(bin_dir / tool))
        return root

    raise EngineInstallError(
        "Extracted reims-vgpu archive does not contain executable bin/reims-ctl or reims-ctl"
    )


def install_prebuilt_engine(
    paths: SimboxPaths,
    tag: str | None = None,
    force: bool = False,
    include_prerelease: bool = False,
) -> EngineStatus:
    """Download, SHA-256 verify, safely extract, and atomically activate a reims-vgpu release."""
    _ensure_free_disk_space(paths.home, MIN_INSTALL_FREE_BYTES)
    try:
        paths.ensure_dirs()
    except OSError as exc:
        raise EngineInstallError(
            f"Failed to prepare simbox directories under {paths.home}: {exc}",
            hint="Check directory permissions or set SIMBOX_HOME to a writable path.",
        ) from exc

    progress.update("checking GitHub releases")
    releases = _fetch_releases(tag=tag)
    release = select_linux_x86_64_release(releases, tag=tag, include_prerelease=include_prerelease)

    _validate_safe_segment(release.version, label="release version")
    _validate_safe_segment(release.archive_asset.name, label="archive asset name")

    releases_root = paths.engine_releases_dir.resolve()
    release_dir = paths.engine_releases_dir / release.version
    if release_dir.parent.resolve() != releases_root or release_dir.name != release.version:
        raise EngineInstallError(f"Resolved release path {release_dir} escapes releases directory")
    if not release_dir.is_symlink() and release_dir.resolve(strict=False).parent != releases_root:
        raise EngineInstallError(f"Resolved release path {release_dir} escapes releases directory")

    if os.path.lexists(release_dir) and not force:
        if (
            release_dir.is_dir()
            and not release_dir.is_symlink()
            and (release_dir / "bin" / "reims-ctl").is_file()
            and not (release_dir / "bin" / "reims-ctl").is_symlink()
            and os.access(release_dir / "bin" / "reims-ctl", os.X_OK)
        ):
            _atomic_update_symlink(paths.engine_current_link, Path("releases") / release.version)
            _source_manifest_path(paths).unlink(missing_ok=True)
            return get_engine_status(paths)
        raise EngineInstallError(
            f"Existing release entry {release_dir} is incomplete or invalid; re-run with --force"
        )

    try:
        download_tmp_dir = Path(
            tempfile.mkdtemp(prefix=f"reims-{release.version}-", dir=paths.downloads_dir)
        )
    except OSError as exc:
        raise EngineInstallError(
            f"Failed to create download staging directory under {paths.downloads_dir}: {exc}",
            hint="Check directory permissions or set SIMBOX_HOME to a writable path.",
        ) from exc
    staging_dir: Path | None = None
    backup_dir: Path | None = None
    failed_dir: Path | None = None

    try:
        progress.update(f"downloading SHA256SUMS for {release.version}")
        checksums_path = _download_to_file(
            release.checksums_asset.download_url,
            download_tmp_dir / "SHA256SUMS",
            timeout=30.0,
            max_bytes=MAX_CHECKSUMS_BYTES,
        )
        try:
            checksums_text = checksums_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            raise EngineInstallError(f"Failed to read downloaded SHA256SUMS: {exc}") from exc

        checksums = parse_sha256sums(checksums_text)
        expected_sha256 = checksums.get(release.archive_asset.name)
        if expected_sha256 is None:
            raise EngineInstallError(
                f"SHA256SUMS does not contain an entry for {release.archive_asset.name!r}"
            )

        archive_path = _download_to_file(
            release.archive_asset.download_url,
            download_tmp_dir / release.archive_asset.name,
            timeout=300.0,
            max_bytes=MAX_ARCHIVE_DOWNLOAD_BYTES,
            progress_what=f"downloading reims-vgpu {release.version}",
        )
        progress.update("verifying SHA-256 checksum")
        verified_sha256 = verify_sha256(archive_path, expected_sha256)

        progress.update("extracting release archive")
        staging_dir = Path(
            tempfile.mkdtemp(prefix=f".stage-{release.version}-", dir=paths.engine_releases_dir)
        )
        safe_extract_tar_gz(archive_path, staging_dir)
        normalized_root = _normalize_extracted_release(staging_dir)

        manifest_payload = {
            "version": release.version,
            "tag": release.tag,
            "sha256": verified_sha256,
            "installed_at": datetime.now(UTC).isoformat(),
            "source": "prebuilt",
            "archive_name": release.archive_asset.name,
        }
        atomic_write_json(normalized_root / "engine-manifest.json", manifest_payload)

        progress.update(f"activating reims-vgpu {release.version}")
        exchanged = False
        had_existing = os.path.lexists(release_dir)
        if had_existing:
            if release_dir.is_dir() and not release_dir.is_symlink():
                exchanged = _try_atomic_dir_exchange(normalized_root, release_dir)
            if exchanged:
                # normalized_root now holds the previous release_dir contents.
                backup_dir = normalized_root
            else:
                backup_dir = paths.engine_releases_dir / (
                    f".backup-{release.version}-{secrets.token_hex(4)}"
                )
                os.rename(release_dir, backup_dir)

        try:
            if not exchanged:
                os.rename(normalized_root, release_dir)
            _atomic_update_symlink(paths.engine_current_link, Path("releases") / release.version)
        except BaseException:
            if backup_dir is not None and os.path.lexists(backup_dir):
                restored = False
                if (
                    exchanged
                    and os.path.lexists(release_dir)
                    and release_dir.is_dir()
                    and not release_dir.is_symlink()
                ):
                    restored = _try_atomic_dir_exchange(backup_dir, release_dir)
                if not restored:
                    if os.path.lexists(release_dir):
                        failed_dir = paths.engine_releases_dir / (
                            f".failed-{release.version}-{secrets.token_hex(4)}"
                        )
                        try:
                            os.rename(release_dir, failed_dir)
                        except OSError:
                            _remove_path_force(release_dir)
                    try:
                        os.rename(backup_dir, release_dir)
                    except OSError as exc:
                        preserved_backup = backup_dir
                        backup_dir = None
                        if exchanged:
                            # Previous release resides under staging_dir; keep it intact.
                            staging_dir = None
                        raise EngineInstallError(
                            "Failed to restore previous engine release; "
                            f"it remains preserved at {preserved_backup}: {exc}"
                        ) from exc
                else:
                    failed_dir = backup_dir
                backup_dir = None
            elif not had_existing and os.path.lexists(release_dir):
                failed_dir = paths.engine_releases_dir / (
                    f".failed-{release.version}-{secrets.token_hex(4)}"
                )
                try:
                    os.rename(release_dir, failed_dir)
                except OSError:
                    _remove_path_force(release_dir)
            raise

        _source_manifest_path(paths).unlink(missing_ok=True)
    finally:
        _remove_path_force(download_tmp_dir)
        if backup_dir is not None:
            _remove_path_force(backup_dir)
        if failed_dir is not None:
            _remove_path_force(failed_dir)
        if staging_dir is not None:
            _remove_path_force(staging_dir)

    return get_engine_status(paths)


_ANSI_ESCAPE_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")
_NINJA_PROGRESS_RE = re.compile(r"^\[([0-9]{1,7})/([0-9]{1,7})\] ")
_CARGO_BAR_RE = re.compile(r"^\s*Building \[[=> ]*\]\s+([0-9]{1,7})/([0-9]{1,7})\b")
_CARGO_COMPILING_RE = re.compile(r"^\s*Compiling ([A-Za-z0-9_.+-]{1,64}) v")
_PHASE_MAX_CHARS = 60


class _SourceBuildProgress:
    """Turn ``scripts/install-ctl.sh`` output into spinner steps.

    ``==> Phase`` lines (the script's ``say``) name the phase; ninja's ``[n/total]`` lines
    and cargo's progress bar (forced on via ``CARGO_TERM_PROGRESS_WHEN=always``) give the
    percentage within it; cargo's ``Compiling <crate>`` lines are the fallback detail.
    """

    def __init__(self) -> None:
        self.phase = "building reims-vgpu"

    def __call__(self, record: str) -> None:
        line = _ANSI_ESCAPE_RE.sub("", record).rstrip()
        if not line:
            return
        if line.startswith("==> "):
            phase = line[4:].split(" (", 1)[0].strip()
            if phase:
                self.phase = phase[:_PHASE_MAX_CHARS]
                progress.update(self.phase)
            return
        match = _NINJA_PROGRESS_RE.match(line) or _CARGO_BAR_RE.match(line)
        if match:
            done, total = int(match.group(1)), int(match.group(2))
            if total > 0 and done <= total:
                pct = done * 100 // total
                progress.update(f"{self.phase} {pct}% ({done}/{total})")
            return
        compiling = _CARGO_COMPILING_RE.match(line)
        if compiling:
            progress.update(f"{self.phase}: compiling {compiling.group(1)}")


def _source_build_env(env: dict[str, str]) -> dict[str, str]:
    """Ask cargo for its progress bar even though its output is a pipe (user settings win)."""
    out = dict(env)
    out.setdefault("CARGO_TERM_PROGRESS_WHEN", "always")
    out.setdefault("CARGO_TERM_PROGRESS_WIDTH", "100")
    return out


def _run_checked(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 300.0,
    on_output: Callable[[str], None] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run ``cmd`` capturing output; with ``on_output``, also stream each output line to it."""
    try:
        if on_output is not None:
            proc: subprocess.CompletedProcess[str] = run_streaming(
                cmd,
                timeout=timeout,
                on_record=on_output,
                cwd=str(cwd) if cwd is not None else None,
                env=env,
                stdin=None,  # keep the caller's stdin, exactly like the capture path
            )
        else:
            proc = subprocess.run(
                cmd,
                cwd=str(cwd) if cwd is not None else None,
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
    except subprocess.TimeoutExpired as exc:
        raise SubprocessError(
            f"Command timed out after {timeout:.0f}s: {' '.join(cmd)}",
            cmd=cmd,
        ) from exc
    except OSError as exc:
        raise SubprocessError(
            f"Failed to launch command {' '.join(cmd)}: {exc}",
            cmd=cmd,
        ) from exc

    if proc.returncode != 0:
        if on_output is not None:
            # Streamed output is full of progress redraws; report what is readable.
            detail = tidy_output(proc.stderr) or tidy_output(proc.stdout) or "no output"
        else:
            detail = proc.stderr.strip() or proc.stdout.strip() or "no output"
        raise SubprocessError(
            f"Command failed (exit {proc.returncode}): {' '.join(cmd)}\n{detail}",
            cmd=cmd,
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
        )
    return proc


def _check_source_dir_symlinks(paths: SimboxPaths, src_dir: Path) -> None:
    """Reject symlinked source parent or checkout directories before/after locking."""
    if (
        src_dir.parent != paths.engine_dir
        and os.path.lexists(src_dir.parent)
        and src_dir.parent.is_symlink()
    ):
        raise EngineInstallError(
            f"Refusing symlinked source parent directory: {src_dir.parent}",
            hint="Remove the symlinked directory under SIMBOX_HOME/engine and retry.",
        )
    if os.path.lexists(src_dir) and src_dir.is_symlink():
        raise EngineInstallError(
            f"Refusing symlinked source checkout directory: {src_dir}",
            hint="Remove the symlinked source checkout and retry.",
        )


def _is_path_within(candidate: Path, root: Path) -> bool:
    """Return True if candidate is at or beneath root by normalized or resolved path."""
    try:
        norm_candidate = Path(os.path.normpath(candidate.absolute()))
        norm_root = Path(os.path.normpath(root.absolute()))
        if norm_candidate.is_relative_to(norm_root):
            return True
    except (OSError, ValueError):
        pass
    try:
        resolved_candidate = candidate.resolve(strict=False)
        resolved_root = root.resolve(strict=False)
        if resolved_candidate.is_relative_to(resolved_root):
            return True
    except (OSError, RuntimeError, ValueError):
        pass
    return False


def install_engine_from_source(
    paths: SimboxPaths,
    ref: str = "master",
    disable_spice: bool | None = None,
    *,
    optimize_tcg: bool = True,
    native_cpu: bool = False,
) -> EngineStatus:
    """Shallow-clone reims-vgpu (no --recursive) and run scripts/install-ctl.sh --yes.

    When ``optimize_tcg=True``, ``PKG_CONFIG`` (when it resolves to a space-free
    absolute executable via relative path or ``PATH`` lookup) and relative entries
    in ``PKG_CONFIG_PATH`` and ``PKG_CONFIG_LIBDIR`` are resolved once against the
    invoking working directory so both the ``liburing`` probe and
    ``scripts/install-ctl.sh`` (which runs with ``cwd=src_dir``) observe
    identical ``pkg-config`` settings. When ``optimize_tcg=False``, those
    environment variables are passed through unmodified.
    """
    validated_ref = _validate_git_ref(ref)
    if disable_spice is not None and not isinstance(disable_spice, bool):
        raise EngineInstallError(
            f"disable_spice must be True, False, or None, got {disable_spice!r}"
        )
    if not isinstance(optimize_tcg, bool):
        raise EngineInstallError(f"optimize_tcg must be a bool, got {optimize_tcg!r}")
    if not isinstance(native_cpu, bool):
        raise EngineInstallError(f"native_cpu must be a bool, got {native_cpu!r}")
    _ensure_free_disk_space(paths.home, MIN_INSTALL_FREE_BYTES)
    if os.path.lexists(paths.engine_dir) and paths.engine_dir.is_symlink():
        raise EngineInstallError(
            f"Refusing symlinked engine directory: {paths.engine_dir}",
            hint="Use a regular directory for SIMBOX_HOME/engine.",
        )
    try:
        paths.ensure_dirs()
    except OSError as exc:
        raise EngineInstallError(
            f"Failed to prepare simbox directories under {paths.home}: {exc}",
            hint="Check directory permissions or set SIMBOX_HOME to a writable path.",
        ) from exc

    git_bin = shutil.which("git")
    if git_bin is None:
        raise EngineInstallError(
            "git is required to build reims-vgpu from source",
            hint="Install git and retry 'simbox engine install --from-source'.",
        )
    bash_bin = shutil.which("bash")
    if bash_bin is None:
        raise EngineInstallError(
            "bash is required to run reims-vgpu's scripts/install-ctl.sh",
            hint="Install bash and retry 'simbox engine install --from-source'.",
        )

    cleanup_warnings: list[str] = []
    src_dir = paths.engine_source_dir
    _check_source_dir_symlinks(paths, src_dir)
    env = dict(os.environ)
    if optimize_tcg:
        _normalize_pkg_config_env(env)
    env["REIMS_INSTALL_SKIP_HOST_CHECKS"] = "1"
    resolved_cargo_root = _resolve_cargo_install_root(env, src_dir)
    if not env.get("CARGO_INSTALL_ROOT") and resolved_cargo_root is not None:
        env["CARGO_INSTALL_ROOT"] = str(resolved_cargo_root)
    if native_cpu:
        if "CARGO_ENCODED_RUSTFLAGS" in env:
            env["CARGO_ENCODED_RUSTFLAGS"] = _append_native_encoded_rustflags(
                env["CARGO_ENCODED_RUSTFLAGS"]
            )
        else:
            env["RUSTFLAGS"] = _append_native_rustflags(env.get("RUSTFLAGS"))
    rust_native_cpu = _rust_env_targets_native_cpu(env)

    qemu_data_root = _resolve_source_installed_qemu_data_root(env, src_dir)
    qemu_cache_root = _resolve_source_installed_qemu_cache_root(env, src_dir)
    cargo_target_root = _resolve_cargo_target_dir(env, src_dir)
    if cargo_target_root is not None and not Path(env["CARGO_TARGET_DIR"]).is_absolute():
        env["CARGO_TARGET_DIR"] = str(cargo_target_root)
    shared_lock_dirs: list[Path] = []
    src_has_git = (src_dir / ".git").exists()
    for dest_root in (resolved_cargo_root, qemu_data_root, qemu_cache_root, cargo_target_root):
        if dest_root is None:
            continue
        inside_uncloned_src = not src_has_git and _is_path_within(dest_root, src_dir)
        if not inside_uncloned_src:
            shared_lock_dirs.append(dest_root)

    progress.update("waiting for source install lock")
    with _source_install_locks(paths, shared_lock_dirs):
        _check_source_dir_symlinks(paths, src_dir)
        if (src_dir / ".git").exists():
            progress.update(f"fetching reims-vgpu {validated_ref}")
            _run_checked(
                [
                    git_bin,
                    "-C",
                    str(src_dir),
                    "fetch",
                    "--depth",
                    "1",
                    "origin",
                    "--",
                    validated_ref,
                ]
            )
            _run_checked([git_bin, "-C", str(src_dir), "checkout", "--force", "FETCH_HEAD"])
        else:
            src_dir.parent.mkdir(parents=True, exist_ok=True)
            if os.path.lexists(src_dir):
                _remove_path_force(src_dir)
            progress.update(f"cloning reims-vgpu {validated_ref}")
            if _FULL_SHA_RE.match(validated_ref):
                src_dir.mkdir(parents=True, exist_ok=True)
                _run_checked([git_bin, "-C", str(src_dir), "init"])
                _run_checked(
                    [git_bin, "-C", str(src_dir), "remote", "add", "origin", "--", REIMS_REPO_URL]
                )
                _run_checked(
                    [
                        git_bin,
                        "-C",
                        str(src_dir),
                        "fetch",
                        "--depth",
                        "1",
                        "origin",
                        "--",
                        validated_ref,
                    ]
                )
                _run_checked([git_bin, "-C", str(src_dir), "checkout", "--force", "FETCH_HEAD"])
            else:
                _run_checked(
                    [
                        git_bin,
                        "clone",
                        "--depth",
                        "1",
                        "--branch",
                        validated_ref,
                        "--",
                        REIMS_REPO_URL,
                        str(src_dir),
                    ]
                )

        install_script = src_dir / "scripts" / "install-ctl.sh"
        if (src_dir / "scripts").is_symlink():
            raise EngineInstallError(
                f"Refusing symlinked directory in source checkout: {src_dir / 'scripts'}",
                hint="Verify no parent directories inside the source checkout are symlinks.",
            )
        if not os.path.lexists(install_script):
            raise EngineInstallError(
                f"Source installer script not found at {install_script}",
                hint="Verify the selected git ref contains scripts/install-ctl.sh.",
            )

        effective_disable_spice = (
            should_disable_spice_for_source_build() if disable_spice is None else disable_spice
        )
        want_disable_qom_cast_debug = optimize_tcg
        want_io_uring = (
            optimize_tcg
            and platform.system() == "Linux"
            and _pkg_config_exists("liburing", min_version=_MIN_LIBURING_VERSION, env=env)
        )
        host_ram_bytes = _detect_host_ram_bytes() if optimize_tcg else None
        want_tcg_tb_2g = (
            optimize_tcg
            and host_ram_bytes is not None
            and host_ram_bytes >= _MIN_TCG_TB_2G_RAM_BYTES
        )

        host_rs = src_dir / "crates" / "reims-ctl" / "src" / "host.rs"
        qemu_rs = src_dir / "crates" / "reims-ctl" / "src" / "qemu.rs"
        original_script: str | None = None
        script_mode: int | None = None
        script_patched = False
        original_host_rs: str | None = None
        host_rs_mode: int | None = None
        host_rs_patched = False
        original_qemu_rs: str | None = None
        qemu_rs_mode: int | None = None
        qemu_rs_patched = False
        applied_tcg_tb_size_mb: int | None = None
        applied_qemu_storage_tuned: bool | None = None
        applied_virtio_io_uring_patched: bool | None = None
        applied_vmapple_iothread_patched: bool | None = None
        applied_legacy_hda_gated: bool | None = None
        qom_cast_debug_disabled: bool | None = None
        io_uring_enabled: bool | None = None
        io_uring_state: str | None = None
        qemu_native_march: bool | None = None
        host_key = _detect_install_ctl_host_key()

        try:
            original_script, script_mode = _read_repo_source_text(install_script, src_dir)

            working_script = original_script
            if effective_disable_spice:
                working_script, _ = _patch_install_ctl_disable_spice(
                    working_script,
                    host_key=host_key,
                )

            if want_disable_qom_cast_debug or want_io_uring or native_cpu:
                working_script, _ = _patch_install_ctl_perf_flags(
                    working_script,
                    disable_qom_cast_debug=want_disable_qom_cast_debug,
                    enable_io_uring=want_io_uring,
                    native_march=native_cpu,
                    host_key=host_key,
                )

            if working_script != original_script:
                script_patched = True
                try:
                    atomic_write_text(install_script, working_script, mode=script_mode)
                except OSError as exc:
                    raise EngineInstallError(
                        f"Failed to patch {install_script}: {exc}",
                        hint="Check write permissions on the cloned reims-vgpu source directory.",
                    ) from exc

            final_match = _find_qemu_configure_block(working_script, host_key=host_key)
            if final_match is not None:
                final_tokens = _tokenize_configure_block(final_match.group(2))
                qom_cast_debug_disabled = (
                    _configure_tri_state_flag(
                        final_tokens,
                        "--disable-qom-cast-debug",
                        "--enable-qom-cast-debug",
                    )
                    is True
                )
                io_uring_enabled = _configure_tri_state_flag(
                    final_tokens,
                    "--enable-linux-io-uring",
                    "--disable-linux-io-uring",
                )
                io_uring_state = (
                    "enabled"
                    if io_uring_enabled is True
                    else ("disabled" if io_uring_enabled is False else "auto")
                )
                qemu_native_march = _configure_has_march(final_tokens, native_only=True)
            elif host_key is None:
                logger.warning(
                    "Unsupported build host %s/%s for scripts/install-ctl.sh QEMU_CONFIGURE=(...) "
                    "in %s; QEMU build flags will not be modified or recorded",
                    platform.system(),
                    platform.machine(),
                    install_script,
                )
            else:
                logger.warning(
                    "Could not locate %s QEMU_CONFIGURE=(...) block in %s; "
                    "QEMU build flags will not be modified or recorded",
                    host_key,
                    install_script,
                )

            if want_tcg_tb_2g or optimize_tcg:
                for parent_dir in (
                    src_dir / "crates",
                    src_dir / "crates" / "reims-ctl",
                    src_dir / "crates" / "reims-ctl" / "src",
                ):
                    if parent_dir.is_symlink():
                        raise EngineInstallError(
                            f"Refusing symlinked directory in source checkout: {parent_dir}",
                            hint=(
                                "Verify no parent directories inside the source checkout are "
                                "symlinks."
                            ),
                        )

            if want_tcg_tb_2g and os.path.lexists(host_rs):
                original_host_rs, host_rs_mode = _read_repo_source_text(host_rs, src_dir)
                patched_host_rs, host_changed = _patch_reims_ctl_tcg_tb_size(
                    original_host_rs,
                    tb_size_mb=_DEFAULT_TCG_TB_SIZE_MB,
                )
                if host_changed:
                    host_rs_patched = True
                    try:
                        atomic_write_text(host_rs, patched_host_rs, mode=host_rs_mode)
                    except OSError as exc:
                        raise EngineInstallError(
                            f"Failed to patch {host_rs} for TCG TB cache size: {exc}",
                            hint="Check permissions on the cloned reims-vgpu source directory.",
                        ) from exc
                    applied_tcg_tb_size_mb = _DEFAULT_TCG_TB_SIZE_MB
                elif (
                    f'(Profile::VmappleArm64, "tcg") => '
                    f'"tcg,thread=multi,tb-size={_DEFAULT_TCG_TB_SIZE_MB}",'
                ) in original_host_rs:
                    applied_tcg_tb_size_mb = _DEFAULT_TCG_TB_SIZE_MB

            if optimize_tcg and os.path.lexists(qemu_rs):
                original_qemu_rs, qemu_rs_mode = _read_repo_source_text(qemu_rs, src_dir)
                qemu_patch = _patch_reims_ctl_qemu_rs(
                    original_qemu_rs,
                    io_uring_enabled=(io_uring_enabled is True),
                )
                if qemu_patch.changed:
                    try:
                        atomic_write_text(qemu_rs, qemu_patch.patched_text, mode=qemu_rs_mode)
                    except OSError as exc:
                        raise EngineInstallError(
                            f"Failed to patch {qemu_rs} for QEMU storage/HDA tuning: {exc}",
                            hint="Check permissions on the cloned reims-vgpu source directory.",
                        ) from exc
                    qemu_rs_patched = True
                applied_qemu_storage_tuned = qemu_patch.qemu_storage_tuned
                applied_virtio_io_uring_patched = qemu_patch.virtio_io_uring_patched
                applied_vmapple_iothread_patched = qemu_patch.vmapple_iothread_patched
                applied_legacy_hda_gated = qemu_patch.legacy_hda_gated

            progress.update("building reims-ctl + QEMU (this can take 10-30 min)")
            _run_checked(
                [bash_bin, str(install_script), "--yes"],
                cwd=src_dir,
                env=_source_build_env(env),
                timeout=1800.0,
                on_output=_SourceBuildProgress(),
            )
        finally:
            if script_patched and original_script is not None:
                try:
                    atomic_write_text(install_script, original_script, mode=script_mode)
                except OSError as exc:
                    rel_script = install_script.relative_to(src_dir).as_posix()
                    warn_msg = (
                        f"Failed to restore original {install_script} after build ({exc}); "
                        f"recover with: git -C {shlex.quote(str(src_dir))} "
                        f"checkout -- {shlex.quote(rel_script)}"
                    )
                    logger.warning("%s", warn_msg)
                    cleanup_warnings.append(warn_msg)
            if host_rs_patched and original_host_rs is not None:
                try:
                    atomic_write_text(host_rs, original_host_rs, mode=host_rs_mode)
                except OSError as exc:
                    rel_host_rs = host_rs.relative_to(src_dir).as_posix()
                    warn_msg = (
                        f"Failed to restore original {host_rs} after build ({exc}); "
                        f"recover with: git -C {shlex.quote(str(src_dir))} "
                        f"checkout -- {shlex.quote(rel_host_rs)}"
                    )
                    logger.warning("%s", warn_msg)
                    cleanup_warnings.append(warn_msg)
            if qemu_rs_patched and original_qemu_rs is not None:
                try:
                    atomic_write_text(qemu_rs, original_qemu_rs, mode=qemu_rs_mode)
                except OSError as exc:
                    rel_qemu_rs = qemu_rs.relative_to(src_dir).as_posix()
                    warn_msg = (
                        f"Failed to restore original {qemu_rs} after build ({exc}); "
                        f"recover with: git -C {shlex.quote(str(src_dir))} "
                        f"checkout -- {shlex.quote(rel_qemu_rs)}"
                    )
                    logger.warning("%s", warn_msg)
                    cleanup_warnings.append(warn_msg)

        progress.update("verifying built binaries")
        # Remove stale prebuilt symlink so find_reims_ctl() resolves the freshly built binary.
        if os.path.lexists(paths.engine_current_link):
            _remove_path_force(paths.engine_current_link)

        binary_sha256: dict[str, str] = {}
        installed_reims_ctl = _resolve_source_installed_reims_ctl(env, src_dir)
        ctl_digest = (
            _hash_regular_file_sha256(installed_reims_ctl)
            if installed_reims_ctl is not None
            else None
        )
        if ctl_digest is not None:
            binary_sha256["reims_ctl"] = ctl_digest
        else:
            applied_tcg_tb_size_mb = None
            rust_native_cpu = None
            applied_qemu_storage_tuned = None
            applied_virtio_io_uring_patched = None
            applied_vmapple_iothread_patched = None
            applied_legacy_hda_gated = None

        qemu_targets: tuple[tuple[str, str], ...] = (
            (("qemu_aarch64", "aarch64"),)
            if host_key in ("Linux/aarch64", "Darwin/arm64")
            else (("qemu_x86_64", "x86_64"), ("qemu_aarch64", "aarch64"))
        )
        qemu_hash_failed = False
        for bin_key, qemu_arch in qemu_targets:
            bin_path = _resolve_source_installed_qemu_binary(qemu_arch, env, src_dir)
            if bin_path is not None:
                digest = _hash_regular_file_sha256(bin_path)
                if digest is not None:
                    binary_sha256[bin_key] = digest
                else:
                    qemu_hash_failed = True

        has_qemu_digest = any(k in binary_sha256 for k in ("qemu_x86_64", "qemu_aarch64"))
        qemu_digests_valid = has_qemu_digest and not qemu_hash_failed
        manifest_spice_disabled: bool | None = (
            effective_disable_spice if qemu_digests_valid else None
        )
        if not qemu_digests_valid:
            for qkey in ("qemu_x86_64", "qemu_aarch64"):
                binary_sha256.pop(qkey, None)
            applied_tcg_tb_size_mb = None
            qemu_native_march = None
            qom_cast_debug_disabled = None
            io_uring_enabled = None
            io_uring_state = None
            applied_virtio_io_uring_patched = None
        elif "qemu_aarch64" not in binary_sha256:
            applied_tcg_tb_size_mb = None

        atomic_write_json(
            _source_manifest_path(paths),
            {
                "source": "source",
                "tag": validated_ref,
                "version": None,
                "spice_disabled": manifest_spice_disabled,
                "tcg_tb_size_mb": applied_tcg_tb_size_mb,
                "native_cpu": _derive_native_cpu(qemu_native_march, rust_native_cpu),
                "qemu_native_march": qemu_native_march,
                "rust_native_cpu": rust_native_cpu,
                "qom_cast_debug_disabled": qom_cast_debug_disabled,
                "io_uring_enabled": io_uring_enabled,
                "io_uring_state": io_uring_state,
                "qemu_storage_tuned": applied_qemu_storage_tuned,
                "virtio_io_uring_patched": applied_virtio_io_uring_patched,
                "vmapple_iothread_patched": applied_vmapple_iothread_patched,
                "legacy_hda_gated": applied_legacy_hda_gated,
                "binary_sha256": binary_sha256,
                "installed_at": datetime.now(UTC).isoformat(),
            },
        )
        status = get_engine_status(paths)

    if cleanup_warnings:
        status = replace(status, warnings=tuple(cleanup_warnings))
    return status
