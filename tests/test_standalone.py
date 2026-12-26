"""Standalone entry view, independent cache and bounded recursive analysis."""
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

from test_native_query import image
from test_native_elf import image as elf_image
from test_native_macho import image as macho_image


def main():
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        cache, unrelated = root / "dfa-cache", root / "unrelated-cache"
        env = dict(os.environ, DFA_CACHE=str(cache), AUTO_REFIRST_CACHE=str(unrelated))

        def run(path, *args, status=0):
            proc = subprocess.run([exe, path, *args, "--json", "--json-errors"], cwd=root, env=env,
                                  capture_output=True, timeout=30)
            assert proc.returncode == status, (proc.returncode, proc.stdout, proc.stderr)
            return json.loads(proc.stderr if status else proc.stdout)

        assert subprocess.check_output([exe, "--version"], env=env).startswith(b"dfa ")
        program = root / "普通程序.exe"
        program.write_bytes(image())
        assert run(program) == run(program, "--explain=entry")
        assert run(program, "--xref=1020")["lines"] == [{"rva": 0x1000, "text": "call"}]
        assert list(cache.rglob("*.qix")) and not unrelated.exists()
        assert "unknown" in run(program, "--run", status=2)["error"]["message"]

        # File strings are opt-in and stay separate from a verified RSDS
        # record. Preserve offsets, handle an odd UTF-16 start, deduplicate.
        windows = r"E:\build tree\jobs\app.exe"
        posix = "/home/dev/src/task.cpp"
        network = r"\\server\share\tests\asset.dll"
        wide = "Z:\\项目\\🟩\\算法.rs"
        parts = bytearray(b"prefix\0https://example.org/assets/unused.pdb\0"
                          b"not-absolute/X.cc\0/tmp/dir/\0C:\\bad\xff\\path.dll\0")
        parts += windows.encode() + b"\0" + windows.encode("utf-16le") + b"\0\0"
        parts += f'file="{posix}":46'.encode() + b"\0"
        parts += network.encode() + b"\0"
        if not len(parts) % 2:
            parts.append(0)
        parts += wide.encode("utf-16le") + b"\0\0"
        # Invalid surrogate and overlong inputs do not become truncated paths.
        parts += "Z:\\invalid\\\ud800.cpp".encode("utf-16le", "surrogatepass") + b"\0\0"
        parts += b"C:\\" + b"dir\\" * 700 + b"long.exe\0"
        paths = root / "paths.dat"
        paths.write_bytes(parts)
        assert "paths" not in run(paths, "--header")
        detail = run(paths, "--header=paths")
        expected = [{"path": value, "encoding": enc, "offset": parts.index(value.encode(enc))}
                    for value, enc in ((windows, "utf8"), (posix, "utf8"), (network, "utf8"),
                                       (wide, "utf-16le"))]
        expected[-1]["encoding"] = "utf16le"
        assert detail["paths"] == expected and "next_skip" not in detail and "pdb_path" not in detail, detail
        first = run(paths, "--header=paths", "--native-limit=2")
        tail = run(paths, "--header=paths", "--native-limit=2", "--native-skip=2")
        assert first["next_skip"] == 2 and "next_skip" not in tail
        assert first["paths"] + tail["paths"] == expected
        for other in ("--asm=entry", "--decompile=entry", "--header-first", "--zip-member=0"):
            assert run(program, "--header", other, status=2)["error"]["kind"] == "usage"

        inner = io.BytesIO()
        with zipfile.ZipFile(inner, "w", zipfile.ZIP_DEFLATED) as stream:
            stream.writestr("app.exe", image())
        archive = root / "程序.zip"
        with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as stream:
            stream.writestr("inner.zip", inner.getvalue())
            stream.writestr("notes/readme.txt", b"hello")
        out = root / "case"
        args = ["--extract", "--recursive", "--artifact-root=" + str(out)]
        result = run(archive, *args)
        assert result["verified_files"] == 3 and not result["partial"], result
        assert (out / "members" / "notes" / "readme.txt").read_bytes() == b"hello"
        child, = [x for x in result["children"] if x["format"] == "PE64-x86-64"]
        assert child["name"].endswith("!inner.zip!app.exe") and child["entry"] == run(program, "--native-limit=3")["lines"]
        assert run(archive, *args) == result
        limited = run(archive, *args, "--artifact-depth=0")
        assert limited["partial"] and all(x["format"] != "PE64-x86-64" for x in limited["children"])
        (out / "members" / "notes" / "readme.txt").write_bytes(b"local edit")
        assert run(archive, *args)["partial"]
        assert (out / "members" / "notes" / "readme.txt").read_bytes() == b"local edit"
        others = root / "other.zip"
        with zipfile.ZipFile(others, "w", zipfile.ZIP_DEFLATED) as stream:
            stream.writestr("linux", elf_image())
            stream.writestr("mac", macho_image())
            stream.writestr("library", macho_image(entry=False))
        platforms = run(others, "--extract", "--recursive")
        assert not platforms["partial"], platforms
        assert {(x["format"], x["entry"][0]["rva"]) for x in platforms["children"] if x.get("entry")} == {
            ("ELF", 0x1000), ("Mach-O", 0x300)}, platforms
        unsafe = root / "unsafe.zip"
        with zipfile.ZipFile(unsafe, "w") as stream:
            stream.writestr("../escape.txt", "test")
        refused = run(unsafe, "--extract")
        assert refused["verified_files"] == 0 and refused["omitted"] == 1 and not (root / "escape.txt").exists()
    print("PASS dfa entry view, independent cache, recursive ZIP analysis and extraction boundaries")


if __name__ == "__main__":
    main()
