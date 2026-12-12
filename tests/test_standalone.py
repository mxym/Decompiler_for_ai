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
