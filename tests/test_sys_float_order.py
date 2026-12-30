"""Ordered FP temporaries, counts, aliasing and rounding at each instruction."""
import json
import math
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_query import program
from cli_views import session_row


def chain(bits, count, kind=""):
    p = "f3" if bits == 32 else "f2"
    lines = []
    def emit(code):
        lines.append(bytes.fromhex(code))

    # Each subtraction rounds before its square. Each addition rounds
    # independently. The input loads may name the same memory.
    for i in range(count):
        reg = int(i != 0)
        off = bits // 8 * (i % 15)
        emit(f"{p}0f10{0x41 + reg * 8:02x}{off:02x}")
        emit(f"{p}0f5c{0x42 + reg * 8:02x}{off:02x}")
        emit(f"{p}0f59{0xc0 + reg * 9:02x}")
        if i:
            emit(p + "0f58c1")
    if kind.startswith("cc"):
        lines.insert(0, bytes.fromhex("31c0"))
        emit("660fefc9")
        emit(("" if bits == 32 else "66") + "0f2fc1")
        emit(f"0f{kind[2:]}c0")
    if kind == "cast":
        emit(p + "0f2cc0")
        emit("660fefc0")
        emit(p + "0f2ac0")
    if kind == "packed":
        emit("660f7eca")
        emit("48c1e220")
        emit("660f7ec0")
        emit("4809d0")
    if kind == "alias":
        emit(p + "0f1101")
        emit(p + "0f100a")
        emit(p + "0f58c1")
    if kind == "lost":
        emit(p + "0f1002")
    if kind == "side":
        emit("b802000000")
    if kind == "width":
        emit(("f2" if bits == 32 else "f3") + "0f58c0")
    if kind == "extra":
        emit(p + "0f1101")
        emit(p + "0f100a")
    emit("c3")
    return lines


def flatten(answer):
    text = [row for line in answer["lines"] for row in line["text"].splitlines()]
    sources = [row for line in answer["lines"] for row in line["src"]]
    assert len(text) == len(sources)
    return list(zip(text, sources))


def fetch(exe, path, commands):
    run = subprocess.run([exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
                         input="".join(c + "\n" for c in commands).encode(),
                         capture_output=True, timeout=15, check=True)
    answers = [json.loads(line) for line in run.stdout.splitlines()]
    assert len(answers) == len(commands) and all("error" not in x for x in answers)
    return answers

def verify(rows, bits, count, alias):
    # Execute the deliberately small scalar language independently.
    # No expression evaluator, compiler or platform FP exception settings.
    def fp(x):
        return struct.unpack("<f", struct.pack("<f", x))[0] if bits == 32 else x

    rng = random.Random(count + bits)
    for trial in range(17):
        def inputs():
            return [fp(math.ldexp(rng.uniform(-1, 1), rng.randrange(-24, 24))) for _ in range(count + 2)]
        left = inputs()
        right = inputs()
        # Equal pointers make the last store visible to a later reload
        # through the other argument.
        if alias and trial % 2:
            right = left
        expected = 0.0
        for i in range(count):
            x = fp(left[i % 15] - right[i % 15])
            expected = fp(expected + fp(x * x))
        if alias:
            expected = fp(expected + (expected if right is left else right[0]))
        values = {}

        def operand(text):
            if text in values:
                return values[text]
            match = re.fullmatch(r"f(32|64)\[arg([12])(?:\s*\+\s*(\d+))?\]", text)
            assert match and int(match[1]) == bits, text
            offset = int(match[3] or 0)
            assert not offset % (bits // 8)
            return (left if match[2] == "1" else right)[offset // (bits // 8)]

        result = None
        for line, _ in rows:
            if line.startswith("return "):
                dst, expr = "", line[7:]
            else:
                dst, expr = line.split("=", 1)
            # Do not ignore the address or collapse two reads.
            assert expr.count("[") <= 1
            op = re.fullmatch(r"([a-z]\d*)\s*([+*-])\s*(.+)", expr)
            if op:
                x, y = operand(op[1]), operand(op[3])
                val = fp(x + y if op[2] == "+" else x - y if op[2] == "-" else x * y)
            else:
                val = operand(expr)
            if not dst:
                result = val
            elif "[" in dst:
                assert alias and dst == f"f{bits}[arg1]"
                left[0] = val
            else:
                assert dst not in values
                values[dst] = val
        assert result == expected, (bits, trial, result, expected, rows)


def main(exe, path):
    checks = [(bits, n, "") for bits in (32, 64) for n in (5, 8, 12, 16)]
    checks += [(bits, 5, kind) for bits in (32, 64) for kind in ("cast", "alias", "side", "lost", "width", "extra")]
    conditions = {
        "cc92": "!({} >= 0.0f)", "cc93": "{} >= 0.0f",
        "cc94": "!islessgreater({}, 0.0f)", "cc95": "islessgreater({}, 0.0f)",
        "cc96": "!({} > 0.0f)", "cc97": "{} > 0.0f",
        "cc9a": "isunordered({}, 0.0f)", "cc9b": "!isunordered({}, 0.0f)"
    }
    checks += [(32, 5, kind) for kind in (*conditions, "packed")]
    bodies = [chain(*item) for item in checks]
    data, entries = program([b"".join(body) for body in bodies])
    path.write_bytes(data)
    cmds = []
    for entry in entries:
        cmds += [session_row(cmd, f"{entry:#x} 80") for cmd in ("explain", "explain detail=full", "asm func:", "explain")]
    answers = fetch(exe, path, cmds)
    for i, (bits, count, kind) in enumerate(checks):
        brief, full, raw, again = answers[4*i:4*i+4]
        assert brief["lines"] == again["lines"] and full["lines"] and raw["lines"]
        rows = flatten(brief)
        if kind in ("side", "lost", "width", "extra"):
            assert not any(row.startswith("return ") for row, _ in rows), rows
            continue
        ip = entries[i]
        want = set()
        for ins in bodies[i]:
            want.add(ip)
            ip += len(ins)
        assert want == {pc for _, group in rows for pc in group}, (kind, rows)
        assert not brief.get("src_truncated") and rows[-1][0].startswith("return "), rows
        if kind in ("", "alias"):
            verify(rows, bits, count, kind == "alias")
        elif kind in conditions:
            result = rows[-2][0].split("=")[0]
            assert rows[-1][0] == "return " + conditions[kind].format(result), rows
        elif kind == "cast":
            assert "cvtt" in rows[-2][0] and f"f{bits}(i32(" in rows[-1][0], rows
        elif kind == "packed":
            assert str(rows).count("bits32(") == 2 and "<< 32" in rows[-1][0], rows
        if count == 16:
            pages = fetch(exe, path, [f"explain {entries[i]:#x} 3 {n}" for n in range(0, len(rows)+1, 3)])
            assert [row for page in pages for row in flatten(page)] == rows
            assert not pages[-1].get("limited")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        main(Path(sys.argv[1]).resolve(), Path(folder) / "scalars.dll")
