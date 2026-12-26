"""Prove each surviving predicate and store in a compact dispatcher graph.

The fixtures are PE bytes with runtime extents, never executed. Compare the
rendered paths against the graph *before* inserting the state machine.
"""
import json
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

from test_native_paths import expected, reconstruct
from test_native_query import program


def machine(seed, form, flaw=None):
    rng = random.Random(seed)
    stack = form in ("stack", "frame", "copy", "table_copy")
    table = form in ("table", "table_copy")
    n = rng.randrange(5, 14)
    keys = list(range(n)) if table else rng.sample(range(20, 0x40000000), n)
    rng.shuffle(keys)
    order = list(range(n))
    rng.shuffle(order)
    graph = [(bool(rng.getrandbits(1)), rng.randrange(i)) if i and i % 2 else i+1
             for i in range(n-1)] + ["ret"]
    data, labels, fixups = bytearray(), {}, []

    def emit(hexbytes):
        data.extend(bytes.fromhex(hexbytes))

    def word(value):
        data.extend(struct.pack("<I", value & 0xffffffff))

    def ref(op, target):
        emit(op)
        fixups.append((len(data), target))
        word(0)

    def write(i):
        emit("c745fc" if form == "frame" else "c7442404" if stack else "41ba")
        word(keys[i])

    def transition(i):
        write(i)
        ref("e9", "next")

    if stack:
        if form == "frame" and flaw != "unbased":
            emit("55 48 89 e5")
        emit("48 83 ec 18")
    if flaw == "bypass":
        emit("45 85 c0")
        ref("0f84", "header")
    write(0)
    if flaw == "escape":
        emit("4c 8d 4c 24 04")
    labels["header"] = len(data)
    if form in ("copy", "table_copy"):
        emit("448b4c2404 44894c2408")
    if table:
        emit("837c2408" if stack else "4183fa")
        data.append(n-1)
        ref("0f87", "default")
        ref("4c8d1d", "slots")
        emit("448b542408" if stack else "4589d2")
        emit("4f630c93 4d01d9")
        labels["jump"] = len(data)
        emit("41ffe1")
    else:
        bias = 0
        for j in order:
            emit({"stack": "817c2404", "frame": "817dfc", "copy": "817c2408",
                  "subtract": "4181ea"}.get(form, "4181fa"))
            word(keys[j]-bias)
            if form == "subtract":
                bias = keys[j]
            ref("0f84", j)
    labels["default"] = len(data)
    if flaw == "effect":
        emit("c74104 07000000")
    ref("e9", "exit")
    for j in order:
        labels[j] = len(data)
        if j == 1:
            if flaw == "value":
                emit("44895104")
            if flaw == "condition":
                emit("0f924104")
            if flaw == "overlap":
                emit("c6442405 02")
            if flaw == "read":
                emit("8b542404")
            # Form the pointer in a business arm, outside the traced update.
            if flaw == "alias":
                emit("488d45f8 8b5004" if form == "frame" else "488d442408 8b50fc")
            if flaw == "copy_base":
                emit("4889e8 8950fc" if form == "frame" else "4889e0 895004")
            op = {"bt": "a3", "bts": "ab", "btr": "b3", "btc": "bb"}.get(flaw)
            if op:
                emit("440f"+op+("4df8" if form == "frame" else "0c24"))
            if flaw == "call":
                emit("834104 01")
                labels["call"] = len(data)
                ref("e8", "helper")
        emit("c701")
        word(101+j)
        edge = graph[j]
        if edge == "ret":
            ref("e9", "exit")
        elif isinstance(edge, tuple):
            emit("4181f8")
            word(301+j)
            ref("0f84" if edge[0] else "0f85", ("take", j))
            transition(j+1)
            labels[("take", j)] = len(data)
            transition(edge[1])
        elif j == 0 and flaw == "input":
            emit("4489442404" if stack else "4589c2")
            ref("e9", "next")
        else:
            transition(edge)
    labels["next"] = len(data)
    ref("e9", "header")
    labels["exit"] = len(data)
    if stack:
        emit("48 83 c4 18")
        if form == "frame" and flaw != "unbased":
            emit("5d")
    emit("c3")
    if table:
        labels["slots"] = len(data)
        for k in range(n):
            word(labels[keys.index(k)]-labels["slots"])
    if flaw == "call":
        labels["helper"] = (len(data)+15) & ~15
    for site, target in fixups:
        struct.pack_into("<i", data, site, labels[target]-site-4)
    return data, graph, labels, keys


def query(exe, path, commands):
    reply = subprocess.run([exe, path, "--session", "--gpu=off"],
                           input=("\n".join(commands)+"\n").encode(), check=True,
                           capture_output=True, timeout=60)
    rows = list(map(json.loads, reply.stdout.splitlines()))
    assert len(rows) == len(commands)
    return rows


def listing(page):
    assert "error" not in page and not page["limited"], page
    return "\n".join(line["text"] for line in page["lines"])


def check(exe, path):
    cases = [(mode, seed, machine(seed, mode)) for mode in
             ("compare", "subtract", "table", "stack", "frame", "copy", "table_copy")
             for seed in range(24)]
    image, ips = program([item[2][0] for item in cases])
    path.write_bytes(image)
    replies = query(exe, path, [f"explain rva:{ip:x} 4096" for ip in ips])
    for ip, (mode, seed, (_, graph, labels, keys)), reply in zip(ips, cases, replies):
        text = listing(reply)
        try:
            actual = reconstruct(re.sub(r"(?m)^ *(?:enter 24|rsp[-+]=24|pop rbp)\n", "", text))
            assert actual == expected(graph, set()), actual
        except Exception as error:
            raise AssertionError((mode, seed, hex(ip), text)) from error
        if "jump" in labels and seed < 2:
            command = f"explain rva:{ip+labels['jump']:x}[*] 4096"
            detail, raw, before, compact, after = query(exe, path, [
                f"decompile rva:{ip:x} 4096", f"function-asm rva:{ip:x} 4096",
                command, f"explain rva:{ip:x} 4096", command])
            assert "switch (" in listing(detail) and "jmp r9" in listing(raw)
            assert listing(compact) == text and before == after
            assert [line["rva"] for line in before["lines"]] == [
                ip+labels[keys.index(k)] for k in range(len(keys))]

    aliases = ("alias", "copy_base", "bt", "bts", "btr", "btc")
    cases = [(mode, flaw, machine(4, mode, flaw)) for mode, flaws in [
        ("compare", ("bypass", "input", "value", "condition", "effect")),
        ("stack", ("input", "escape", "read", "overlap", "effect", *aliases)),
        ("frame", ("unbased", *aliases)),
        ("table", ("bypass", "input", "value", "condition", "effect")),
    ] for flaw in flaws]
    image, ips = program([c[2][0] for c in cases])
    path.write_bytes(image)
    replies = query(exe, path, [f"explain rva:{ip:x} 4096" for ip in ips])
    for (mode, flaw, _), reply in zip(cases, replies):
        text = listing(reply)
        token = {"stack": "[rsp+4]", "frame": "[rbp-4]", "compare": "r10d", "table": "switch ("}[mode]
        assert token in text, (mode, flaw, text)
        if flaw == "effect":
            assert "mem32[rcx+4]=7" in text, text

    # The preceding memory update replaces the flags before the call.
    # The helper overwrites R10. The call and write must remain visible.
    data, _, labels, _ = machine(4, "compare", "call")
    image, (entry, helper) = program([data, bytes.fromhex("41ba 00000000 c3")])
    assert helper == entry+labels["helper"]
    path.write_bytes(image)
    site = entry+labels["call"]
    commands = ["explain entry 4096", "decompile entry 4096", "function-asm entry 4096",
                f"explain call:rva:{site:x} 1", "calls entry 4096"]
    compact, detail, raw, focused, calls = query(exe, path, commands)
    text = listing(compact)
    assert "r10d" not in text and "[rcx+4]" in text, text
    assert "r10d" in listing(detail) and "r10d" in listing(raw)
    assert [x["rva"] for x in calls["lines"]] == [site], calls
    assert focused["lines"][0]["rva"] == site and f"{helper:x}" in focused["lines"][0]["text"], focused
    assert query(exe, path, commands[::-1])[::-1] == [compact, detail, raw, focused, calls]
    pages = query(exe, path, ["explain entry 3"] + ["next"]*((len(text.splitlines())-1)//3))
    assert "\n".join(line["text"] for page in pages for line in page["lines"]) == text
    assert all(page["next_skip"] == 3*(i+1) for i, page in enumerate(pages[:-1]))
    assert not pages[-1]["limited"]
    assert {p["lines"][0]["rva"] for p in pages} <= {x["rva"] for x in raw["lines"]}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"states.dll")
