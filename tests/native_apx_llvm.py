"""Optional llvm-mc cross-check for x64 extensions. Never execute the fixture."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_native_query import program
from cli_views import session_row


def instructions():
    ptr = {16: "word", 32: "dword", 64: "qword", 128: "xmmword", 256: "ymmword", 512: "zmmword"}
    reg = {64: "xmm", 128: "xmm", 256: "ymm", 512: "zmm"}
    for n in range(16, 32):
        i, j = (n * 7 + 3) % 16 + 16, (n + 5) % 16 + 16
        addr = f"[r{n}+r{i}*4-32]"
        for op in ("push2", "push2p", "pop2", "pop2p"):
            yield f"{op} r{n}, r{i}"
        for suffix, size in (("b", "byte"), ("w", "word"), ("d", "dword"), ("", "qword")):
            a, b, c = (f"r{r}{suffix}" for r in (n, i, j))
            yield f"mov {a}, {b}"
            yield f"mov {size} ptr {addr}, {c}"
            yield f"mov {c}, {size} ptr {addr}"
            yield f"ctestne {{dfv=zf}} {a}, 1"
            yield f"ccmpne {{dfv=zf}} {a}, 1"
            for op in ("add", "sub", "and", "or", "xor"):
                yield f"{op} {a}, {b}, {c}"
                yield f"{{nf}} {op} {c}, {a}, 5"
        k = n % 7 + 1
        for mask in ("", f" {{k{k}}}", f" {{k{k}}} {{z}}"):
            store = "{z}" not in mask
            for op, size in (("ss", "dword"), ("sd", "qword")):
                yield f"vmov{op} xmm{n}{mask}, {size} ptr {addr}"
                if store:
                    yield f"vmov{op} {size} ptr {addr}{mask}, xmm{n}"
            for width in (128, 256, 512):
                v = reg[width]
                mem = f"{ptr[width]} ptr {addr}"
                dst = f"{v}{n}{mask}"
                for op in ("dqu8", "dqu16", "dqu32", "dqu64", "ups", "upd", "aps", "apd", "dqa32", "dqa64"):
                    yield f"vmov{op} {dst}, {mem}"
                    if store:
                        yield f"vmov{op} {mem}{mask}, {v}{n}"
                for elt in "bwdq":
                    for sign in ("s", "u"):
                        for op in ("min", "max"):
                            args = f"vp{op}{sign}{elt} {dst}, {v}{i}, "
                            yield args + mem
                            if elt in "dq":
                                size = 32 if elt == "d" else 64
                                yield args + f"{ptr[size]} ptr {addr}{{1to{width // size}}}"
                for sign in ("sx", "zx"):
                    for elt, ratio in (("bw", 2), ("bd", 4), ("bq", 8), ("wd", 2), ("wq", 4), ("dq", 2)):
                        yield f"vpmov{sign}{elt} {dst}, {ptr[width // ratio]} ptr {addr}"
                for sign in ("", "u"):
                    yield f"vcvt{sign}dq2pd {dst}, {ptr[width // 2]} ptr {addr}"
                    yield f"vcvt{sign}dq2ps {dst}, {mem}"
                    yield f"vcvt{sign}qq2pd {dst}, {mem}"
                    yield f"vcvt{sign}qq2ps {reg[width // 2]}{n}{mask}, {mem}"


def normalized(text):
    # Ignore only radices, whitespace and the order of the two scale factors.
    text = re.sub(r"0x[\da-f]+", lambda m: str(int(m[0], 16)), text)
    text = re.sub(r"([248])\*(r\d+)", r"\2*\1", text)
    return "".join(text.split())


def check(exe, llvm_mc, root):
    cases = list(instructions())
    source = ".intel_syntax noprefix\n" + "\n".join(cases) + "\n"
    lines = subprocess.check_output([llvm_mc, "--triple=x86_64", "--show-encoding", "--output-asm-variant=1"],
                                    input=source.encode(), timeout=60).decode().splitlines()
    encoded = []
    for line in lines:
        text, sep, payload = line.partition("# encoding:")
        if sep:
            raw = bytes(int(b, 16) for b in re.findall(r"0x([\da-f]{2})", payload))
            assert raw and len(raw) <= 15, line
            encoded.append((raw, text.strip()))
    assert len(encoded) == len(cases)
    groups = [encoded[i:i+16] + [(b"\xc3", "ret")] for i in range(0, len(encoded), 16)]
    data, starts = program([b"".join(raw for raw, _ in group) for group in groups])
    path = root / "matrix.exe"
    path.write_bytes(data)
    commands = [session_row(command, f"rva:{ip:x} {len(group)}") for group, ip in zip(groups, starts)
                for command in ("asm", "asm func:", "explain detail=full")]
    raw = subprocess.check_output([exe, path, "--json=v1", "--session", "--gpu=off"],
                                  input=("\n".join(commands) + "\n").encode(), timeout=60)
    pages = raw.splitlines()
    assert len(pages) == len(commands)
    for i, page in enumerate(pages):
        rows = json.loads(page)["lines"]
        ip, group = starts[i // 3], groups[i // 3]
        assert len(rows) == len(group), (commands[i], rows, group)
        for row, (body, expected) in zip(rows, group):
            assert row["rva"] == ip and normalized(row["text"]) == normalized(expected), (
                commands[i], hex(ip), body.hex(), row, expected)
            ip += len(body)
    print(f"{len(cases)} instruction encodings checked in {len(pages)} pages")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        os.environ["DFA_CACHE"] = str(Path(folder) / "cache")
        check(sys.argv[1], sys.argv[2], Path(folder))
