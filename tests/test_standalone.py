"""Standalone entry views, independent cache and embedded paths."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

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
            proc = subprocess.run([exe, path, *args, "--json=v1"], cwd=root, env=env,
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
        default = run(program, "--header")
        assert run(program, "--header", "--detail=compact") == default
        full = run(program, "--header", "--detail=full")
        assert full["entry_rva"] == default["entry_rva"]
        assert "triage" not in default  # v1 keeps its small legacy header
        assert full["triage"]["local_entropy"]["high_windows"] == []
        assert full["triage"]["pe_links"]["api_set_contracts"] == []
        for other in ("--asm=entry", "--explain=entry", "--source-map", "--detail=invalid"):
            assert run(program, "--header", other, status=2)["error"]["kind"] == "usage"

        # A trailer outside the mapped image must not change the default entry
        # or redirect a query into data following the executable.
        trailer = b"PK\x05\x06" + bytes(18)
        for name, payload, entry in (("pe", image(), 0x1000), ("linux", elf_image(), 0x1000),
                                     ("mac", macho_image(), 0x300)):
            target = root / name
            target.write_bytes(payload)
            answer = run(target, "--explain=entry", "--native-limit=3")
            assert answer["lines"][0]["rva"] == entry
            assert run(target, "--native-limit=3") == answer
            target.write_bytes(payload + trailer)
            assert run(target, "--native-limit=3") == answer
        library = root / "library"
        library.write_bytes(macho_image(entry=False))
        assert run(library) == run(library, "--header")
        data = root / "trailer.bin"
        data.write_bytes(trailer)
        assert run(data) == run(data, "--header") == {"format": "unknown", "bytes": len(trailer)}
        assert run(data, "--bytes=off:0..off:4")["bytes"] == "50 4b 05 06"
    print("PASS dfa entry views, independent cache and embedded paths")


if __name__ == "__main__":
    main()
