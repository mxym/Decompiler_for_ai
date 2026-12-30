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


def machine(seed, form, flaw=None, choice=None):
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
        if j == 2 and flaw == "live_temp":
            emit("44895904")
        if j == 2 and flaw == "live_upper":
            emit("6644895104")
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
        elif j == 1 and choice in ("bit", "neg", "borrow"):
            # Interpret a set bit, a nonzero value or an unsigned borrow
            # as a true observation in the abstract two-way graph.
            yes, no = (edge[1], j+1) if edge[0] else (j+1, edge[1])
            if choice == "bit":
                emit("4589c2 4183e201 41f7da")
            elif choice == "neg":
                emit("4589c2 41f7da 4519d2")
            else:
                emit("4181f8")
                word(301+j)
                emit("4519d2")
            emit("4181e2")
            word(keys[yes]-keys[no])
            emit("4181c2")
            word(keys[no])
            ref("e9", "next")
        elif isinstance(edge, tuple) and choice in ("set", "extend", "cmov"):
            if choice == "set":
                emit("4531d2")
            if j == 1 and flaw == "jump_in":
                emit("4585c9")
                ref("0f84", "use")
            emit("418138" if j == 1 and flaw == "memory_cmp" else "4181f8")
            word(301+j)
            if choice == "cmov":
                emit("41ba")
                word(keys[j+1])
                emit("41bb")
                word(keys[edge[1]])
                if j == 1:
                    labels["use"] = len(data)
                if j == 1 and flaw == "memory_move":
                    emit("450f4411")
                else:
                    emit("450f44d3" if edge[0] else "450f45d3")
            else:
                emit("410f94c2" if edge[0] else "410f95c2")
                if choice == "extend":
                    bad = {"old_high": "", "wrong_byte": "450fb6d1",
                           "wide_input": "450fb7d2", "narrow_result": "66450fb6d2"}
                    emit(bad.get(flaw, "450fb6d2") if j == 1 else "450fb6d2")
                emit("41f7da 4181e2")
                word(keys[edge[1]]-keys[j+1])
                emit("4181c2")
                word(keys[j+1])
            if stack:
                emit("448955fc" if form == "frame" else "4489542404")
            ref("e9", "next")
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
    reply = subprocess.run([exe, path, "--json=v1", "--session=full", "--gpu=off"],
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
    cases += [(mode+"-"+choice, seed, machine(seed, mode, choice=choice))
              for mode in ("compare", "subtract", "table", "stack", "frame", "copy", "table_copy")
              for choice in ("set", "extend", "cmov") for seed in range(24)]
    cases += [(mode+"-"+choice, seed, machine(seed, mode, choice=choice))
              for mode in ("compare", "subtract", "table")
              for choice in ("bit", "neg", "borrow") for seed in range(8)]
    image, ips = program([item[2][0] for item in cases])
    path.write_bytes(image)
    replies = query(exe, path, [f"explain rva:{ip:x} 4096" for ip in ips])
    for ip, (mode, seed, (_, graph, labels, keys)), reply in zip(ips, cases, replies):
        text = listing(reply)
        try:
            graph_text = re.sub(r"(?m)^ *(?:enter 24|rsp[-+]=24|pop rbp)\n", "", text)
            for choice, yes, no in [("bit", "r8d & 1", "!(r8d & 1)"), ("neg", "r8d != 0", "!r8d"),
                                    ("borrow", "u32(r8d) < 302", "u32(r8d) >= 302")]:
                if mode.endswith("-"+choice):
                    graph_text = graph_text.replace(no, "r8d != 302").replace(yes, "r8d == 302")
            actual = reconstruct(graph_text)
            assert actual == expected(graph, set()), actual
        except Exception as error:
            raise AssertionError((mode, seed, hex(ip), text)) from error
        if "jump" in labels and seed < 2:
            command = f"explain rva:{ip+labels['jump']:x}[*] 4096"
            detail, raw, before, compact, after = query(exe, path, [
                f"explain detail=full rva:{ip:x} 4096", f"asm func:rva:{ip:x} 4096",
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
    cases += [(mode, flaw, machine(4, mode, flaw, choice))
              for mode in ("compare", "table") for choice, flaws in [
                  ("cmov", ("memory_move", "memory_cmp", "live_temp", "jump_in", "input")),
                  ("extend", ("old_high", "wrong_byte", "wide_input", "narrow_result", "live_upper")),
                  ("set", ("memory_cmp", "bypass", "effect", "condition")),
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

    for choice in (None, "set", "extend", "cmov"):
        check_call(exe, path, choice)


def check_call(exe, path, choice):
    # The preceding memory update replaces the flags before the call.
    # The helper overwrites the temporaries. Preserve the call and write.
    data, _, labels, _ = machine(4, "compare", "call", choice)
    overwrite = bytes.fromhex("41ba 00000000 41bb 00000000 c3")
    image, (entry, helper) = program([data, overwrite])
    assert helper == entry+labels["helper"]
    path.write_bytes(image)
    site = entry+labels["call"]
    commands = ["explain entry 4096", "explain detail=full entry 4096", "asm func:entry 4096",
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

    # A read by the helper before its overwrite makes the state visible.
    image, _ = program([data, bytes.fromhex("44895108") + overwrite])
    path.write_bytes(image)
    compact, calls = query(exe, path, [commands[0], commands[-1]])
    assert "r10d" in listing(compact), compact
    assert [x["rva"] for x in calls["lines"]] == [site]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"states.dll")
