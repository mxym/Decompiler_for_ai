"""Install the pinned Windows x64 Rizin/Ghidra backend for native queries."""
import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import shutil
import tempfile
import urllib.request
import zipfile

VERSION = "2.5.0"
ARCHIVE = f"Cutter-v{VERSION}-Windows-x86_64.zip"
URL = f"https://github.com/rizinorg/cutter/releases/download/v{VERSION}/{ARCHIVE}"
SHA256 = "a04154a03a392dbf5886a629938582f7d23a93636fa0611c3e1c34905b197e69"


def needed(path):
    name = path.as_posix()
    if len(path.parts) == 1:
        return (name in {"rizin.exe", "z.dll"} or name.startswith("rz_") and name.endswith(".dll")
                or name.startswith(("lib", "vcruntime", "msvcp")) and name.endswith(".dll"))
    return (name == "lib/rizin/plugins/core_ghidra.dll"
            or name.startswith(("lib/rizin/plugins/rz_ghidra_sleigh/x86", "share/types/",
                                "share/cc/", "share/format/", "share/syscall/", "share/opcodes/")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="use an existing official release ZIP")
    args = parser.parse_args()
    if os.name != "nt":
        parser.error("this backend package targets Windows x64")
    parent = Path(os.environ["LOCALAPPDATA"]) / "dfa" / "engines"
    dest = parent / "rizin-cutter-2.5.0"
    marker = dest / "archive.sha256"
    owned = marker.is_file() and marker.read_text().strip() == SHA256
    if owned and all((dest / name).is_file() for name in ("rizin.exe", "z.dll", "lib/rizin/plugins/core_ghidra.dll")):
        print(dest)
        return
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        archive = args.archive
        if archive is None:
            archive = Path(tmp) / ARCHIVE
            with urllib.request.urlopen(URL, timeout=120) as response, archive.open("wb") as output:
                shutil.copyfileobj(response, output)
        with archive.open("rb") as source:
            digest = hashlib.file_digest(source, "sha256").hexdigest()
        if digest != SHA256:
            raise SystemExit("release archive failed SHA-256 verification")
        stage = Path(tmp) / "engine"
        with zipfile.ZipFile(archive) as bundle:
            for item in bundle.infolist():
                member = PurePosixPath(item.filename)
                if (item.is_dir() or not member.parts or member.parts[0] != ARCHIVE[:-4]
                        or ".." in member.parts):
                    continue
                rel = PurePosixPath(*member.parts[1:])
                if not needed(rel):
                    continue
                dst = stage / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                with bundle.open(item) as source, dst.open("wb") as output:
                    shutil.copyfileobj(source, output)
        (stage / "archive.sha256").write_text(SHA256 + "\n")
        if owned:
            for source in stage.rglob("*"):
                target = dest / source.relative_to(stage)
                if source.is_file() and not target.exists():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    source.rename(target)
        else:
            stage.rename(dest)
    print(dest)


if __name__ == "__main__":
    main()
