"""Semantics and source paging of the full control-flow projection."""
from collections import defaultdict
from math import ceil
from pathlib import Path
import json
import re
import struct
import subprocess
import sys
import tempfile

from test_sys_core_dataflow import write_fixture


REG = ("eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
       "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d")
MASK32 = (1 << 32) - 1


class Code:
    def __init__(self, argument, pointer, variant):
        self.data = bytearray()
        self.labels = {}
        self.fixups = []
        self.argument = argument
        self.pointer = pointer
        self.value = 10 if variant else argument
        self.variant = variant
        if variant:
            self.registers(0x89, self.value, argument)
        if variant == 2:
            self.emit(0x90, 0x90)

    def emit(self, *raw):
        self.data.extend(raw)

    def prefix(self, rm, reg):
        rex = 0x40 | ((reg >> 3) << 2) | (rm >> 3)
        if rex != 0x40:
            self.emit(rex)

    def registers(self, opcode, dst, src):
        self.prefix(dst, src)
        self.emit(opcode, 0xc0 | ((src & 7) << 3) | (dst & 7))

    def immediate(self, group, dst, number):
        self.prefix(dst, 0)
        self.emit(0x83, 0xc0 | (group << 3) | (dst & 7), number)

    def memory(self, opcode, src, offset):
        self.prefix(self.pointer, src)
        self.emit(opcode, (0x40 if offset else 0) | ((src & 7) << 3) | (self.pointer & 7))
        if offset:
            self.emit(offset)

    def store(self, number, offset=0):
        self.memory(0xc7, 0, offset)
        self.data.extend(struct.pack("<I", number))

    def zero_test(self):
        self.registers(0x85, self.value, self.value)

    def mark(self, label):
        self.labels[label] = len(self.data)

    def edge(self, target, cc=None):
        if cc is None:
            self.emit(0xe9)
        else:
            self.emit(0x0f, 0x80+cc)
        self.fixups.append((len(self.data), target, cc))
        self.emit(0, 0, 0, 0)

    def patch(self):
        for at, label, _ in self.fixups:
            struct.pack_into("<i", self.data, at, self.labels[label]-at-4)
        return self.data

    def edge_sources(self, entry, sequenced=False):
        return {entry+at-(1 if cc is None else 2) for at, target, cc in self.fixups
                if sequenced or cc is not None or self.labels[target]!=at+4}


def diamond(f, frame=False):
    if frame:
        f.emit(0x48, 0x83, 0xec, 0x28)
    f.zero_test()
    if f.variant == 2:
        f.edge("zero", 4)
        f.immediate(7, f.value, 2)
        f.edge("default", 5)
        f.store(22)
    else:
        f.edge("other", 5)
        f.store(11)
    f.edge("join")
    f.mark("join")
    f.memory(0x83, 0, 4)
    f.emit(2)
    f.memory(0x8b, 0, 0)
    if frame:
        f.emit(0x48, 0x83, 0xc4, 0x28)
    f.emit(0xc3)
    if f.variant == 2:
        f.mark("zero")
        f.emit(0x90)
        f.store(11)
    else:
        f.mark("other")
        f.immediate(7, f.value, 2)
        f.edge("default", 5)
        f.store(22)
    f.edge("join")
    f.mark("default")
    f.store(33)
    f.edge("join")
    return f


def loop(f):
    f.registers(0x31, 0, 0)
    f.mark("head")
    f.zero_test()
    f.edge("done", 4)
    f.immediate(5, f.value, 1)
    f.immediate(7, f.value, 2)
    f.edge("head", 4)
    f.immediate(7, f.value, 1)
    f.edge("done", 4)
    if f.variant == 2:
        f.emit(0x90, 0x90)
    f.registers(0x01, 0, f.value)
    f.edge("head")
    f.mark("done")
    f.memory(0x89, 0, 0)
    f.emit(0xc3)
    return f


def rotated(f):
    f.registers(0x31, 0, 0)
    f.edge("head")
    f.mark("update")
    f.immediate(5, f.value, 1)
    f.edge("done", 4)
    f.mark("head")
    f.zero_test()
    f.edge("done", 4)
    if f.variant == 2:
        f.emit(0x90)
    f.registers(0x01, 0, f.value)
    f.edge("update")
    f.mark("done")
    f.memory(0x89, 0, 0)
    f.emit(0xc3)
    return f


def irreducible(f):
    f.registers(0x31, 0, 0)
    f.registers(0x85, 8, 8)
    f.edge("other", 5)
    f.mark("inside")
    f.immediate(0, 0, 5)
    f.zero_test()
    f.edge("done", 4)
    f.mark("other")
    f.immediate(5, f.value, 1)
    f.immediate(7, f.value, 1)
    f.edge("inside", 5)
    f.mark("done")
    f.memory(0x89, 0, 0)
    f.emit(0xc3)
    return f


def unknown(f):
    f.zero_test()
    f.edge("other", 5)
    f.store(11)
    f.edge("join")
    f.mark("join")
    f.emit(0x41, 0xff, 0xe0)
    f.mark("other")
    f.store(22)
    f.edge("join")
    return f


def lazy_gate(f, lateral):
    if lateral:
        f.registers(0x85, 8, 8)
        f.edge("second", 5)
    f.zero_test()
    f.edge("fallback", 4)
    f.edge("second")
    f.mark("fallback")
    f.store(22)
    f.edge("join")
    f.mark("join")
    f.memory(0x8b, 0, 0)
    f.emit(0xc3)
    f.mark("second")
    f.memory(0x83, 7, 8)
    f.emit(0)
    f.edge("fallback", 4)
    f.store(11)
    f.edge("join")
    return f


def body_rows(answer):
    return [(t, tuple(int(a, 16) for a in src)) for group in answer["lines"]
            for t, src in zip(group["text"].split("\n"), group["src"], strict=True)]


def check_edge_sources(code, rows):
    expected = code.edge_sources(0x1000)
    all_edges = code.edge_sources(0x1000, sequenced=True)
    landings = {0x1000+at-1: 0x1000+code.labels[target]
                for at, target, cc in code.fixups if cc is None}
    assert expected <= {p for _, sources in rows for p in sources}, rows
    for text, sources in rows:
        text = text.strip()
        if any(pc in all_edges for pc in sources):
            assert re.match(r"(?:L[0-9a-f]+:|if\b|while\b|do\b|\}|case\b|goto\b|break\b|continue\b)", text), (text, sources)
        if text in ("break;", "continue;") or text.startswith("goto "):
            assert set(sources) <= all_edges, (text, sources)
        if (label := re.fullmatch(r"L([0-9a-f]+):", text)) and sources:
            assert all(landings.get(pc) == int(label[1], 16) for pc in sources), (text, sources)


class Pseudocode:
    """Lower the fixture's visible constructs and execute their effects."""

    def __init__(self, rows):
        self.tokens = []
        self.labels = {}
        self.program = []
        for text, _ in rows:
            text = re.sub(r"/\*.*?\*/", "", text).strip()
            if not text or text.removesuffix(";") == "nop":
                continue
            if match := re.match(r"(L[0-9a-f]+):\s*(.*)", text):
                self.tokens.append(match[1]+":")
                text = match[2]
            if text.startswith("} ") and not text.startswith("} while"):
                self.tokens.append("}")
                text = text[2:]
            if text:
                self.tokens.append(text)
        self.pos = 0
        self.block(None)
        assert self.pos == len(self.tokens), self.tokens[self.pos:]

    def add(self, op, *args):
        pc = len(self.program)
        self.program.append([op, *args])
        return pc

    def pop(self):
        text = self.tokens[self.pos]
        self.pos += 1
        return text

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else ""

    @staticmethod
    def condition(text):
        start = text.index("(")
        nesting = 1
        for i in range(start+1, len(text)):
            nesting += (text[i] == "(") - (text[i] == ")")
            if not nesting:
                return text[start+1:i], text[i+1:].strip()
        raise AssertionError(text)

    def statement(self, text, loop):
        if text.startswith("if"):
            cond, body = self.condition(text)
            test = self.add("unless", cond, None)
            if body == "{":
                self.block(loop)
                assert self.pop() == "}"
            else:
                self.statement(body, loop)
            if self.peek().startswith("else"):
                tail = self.add("jump", None)
                self.program[test][2] = len(self.program)
                alternate = self.pop()[4:].strip()
                if alternate == "{":
                    self.block(loop)
                    assert self.pop() == "}"
                else:
                    self.statement(alternate, loop)
                self.program[tail][1] = len(self.program)
            else:
                self.program[test][2] = len(self.program)
        elif text.startswith("switch"):
            selector, body = self.condition(text)
            assert body == "{"
            targets = {}
            self.add("dispatch", selector.split(" at ", 1)[0], targets)
            frame = {"break": [], "continue": []}
            while self.peek().startswith("case "):
                keys = self.pop()[5:-1].strip("[]")
                for interval in keys.split(","):
                    low, _, high = interval.partition("..")
                    for slot in range(int(low), int(high or low)+1):
                        assert slot not in targets, keys
                        targets[slot] = len(self.program)
                while self.peek() and not self.peek().startswith(("case ", "}")):
                    self.statement(self.pop(), frame)
            assert self.pop() == "}" and not frame["continue"]
            for exit_ in frame["break"]:
                self.program[exit_][1] = len(self.program)
        elif text.startswith("while") or text == "do {":
            before = len(self.program)
            frame = {"break": [], "continue": []}
            if text != "do {":
                cond, body = self.condition(text)
                assert body == "{"
                exit_gate = self.add("unless", cond, None)
                self.block(frame)
                assert self.pop() == "}"
                self.add("jump", before)
                self.program[exit_gate][2] = len(self.program)
                again = before
            else:
                self.block(frame)
                latch = self.pop()
                assert latch.startswith("} while"), latch
                cond, _ = self.condition(latch)
                again = self.add("when", cond, before)
            for exit_ in frame["break"]:
                self.program[exit_][1] = len(self.program)
            for cont in frame["continue"]:
                self.program[cont][1] = again
        elif text.removesuffix(";") in ("break", "continue"):
            loop[text.removesuffix(";")].append(self.add("jump", None))
        elif text.startswith("goto "):
            self.add("label", text[5:].removesuffix(";"))
        elif text.endswith(":"):
            self.labels[text[:-1]] = len(self.program)
        elif text.startswith("return "):
            self.add("return", text[7:].removesuffix(";"))
        elif text == "ret();":
            self.add("return", "eax")
        else:
            self.add("effect", text.removesuffix(";"))

    def block(self, loop):
        while self.peek() and not self.peek().startswith("}"):
            self.statement(self.pop(), loop)

    def evaluate(self, value, argument, second, memory_input=None):
        registers = defaultdict(int, {REG[argument]: value, "rcx": value, "edx": second,
                                     "r8d": second, "rsp": 0x10000})
        memory = defaultdict(int)
        writes = []
        reads = []
        flags = {"ZF": False}
        if memory_input is not None:
            memory[8] = memory_input

        def offset(expr):
            if not re.fullmatch(r"(?:rdx|rsi|r8)(?:\+\$[0-9a-f]+)?", expr):
                raise AssertionError(expr)
            return int(expr.partition("$")[2] or "0", 16)

        def eval_value(expr):
            expr = expr.strip()
            for separator, both in ((" || ", False), (" && ", True)):
                # Only split operators in the top-level predicate. An
                # inner pair may itself short-circuit a memory access.
                depth = 0
                for i, character in enumerate(expr):
                    depth += (character == "(") - (character == ")")
                    if not depth and expr.startswith(separator, i):
                        left = bool(eval_value(expr[:i]))
                        if left != both:
                            return left
                        return bool(eval_value(expr[i+len(separator):]))
            if expr.startswith("(") and self.condition(expr)[1] == "":
                return eval_value(expr[1:-1])
            if match := re.fullmatch(r"[ui](32|64)\((.*)\)", expr):
                return eval_value(match[2]) & ((1 << int(match[1]))-1)
            if expr.startswith("image+0x"):
                return int(expr[6:], 16)
            if match := re.fullmatch(r"(?:mem32)?\[([^\]]+)\]", expr):
                at = offset(match[1])
                reads.append(at)
                return memory[at]
            if expr.startswith("!"):
                return not eval_value(expr[1:])
            if expr == "true":
                return True
            if expr in flags:
                return flags[expr]
            for op in ("==", "!="):
                if op in expr:
                    left, right = expr.split(op, 1)
                    return (eval_value(left) == eval_value(right)) == (op == "==")
            if match := re.fullmatch(r"(.+?)\s*([<>]=?)\s*(.+)", expr):
                left, op, right = match.groups()
                first, last = eval_value(left), eval_value(right)
                return {"<": first<last, "<=": first<=last, ">": first>last, ">=": first>=last}[op]
            if re.fullmatch(r"(?:e[a-z]{2}|r[a-z0-9]{2,3}|arg1|v[0-9]+)", expr):
                return value if expr == "arg1" else registers[expr]
            try:
                return int(expr.replace("$", "0x"), 0)
            except ValueError as err:
                raise AssertionError(expr) from err

        def effect(text):
            text = text.replace(" ", "")
            if match := re.fullmatch(r"(?:(\w+),)?flags=(sub(?:32)?|test|cmp(?:32)?)\(([^()]*)\)", text):
                values = [eval_value(s) for s in match[3].split(",")]
                reduced = values[0] if match[2] == "test" else (values[0]-values[1]) & MASK32
                flags["ZF"] = reduced == 0
                if match[1]:
                    registers[match[1]] = reduced
                return
            match = re.fullmatch(r"(.+?)(\+=|-=|=)(.+)", text)
            assert match, text
            lhs, op, rhs = match.groups()
            if "," in lhs:
                dst = lhs.split(",")
                values = [eval_value(s) for s in rhs.split(",")]
                assert op == "=" and len(dst) == len(values), text
                registers.update(zip(dst, values))
                return
            out = eval_value(rhs)
            if op != "=":
                out = eval_value(lhs)+(out if op == "+=" else -out)
            out &= MASK32
            if mem := re.fullmatch(r"(?:mem32)?\[([^\]]+)\]", lhs):
                at = offset(mem[1])
                memory[at] = out
                writes.append((at, out))
            else:
                registers[lhs] = out

        pc = 0
        for _ in range(256):
            kind, *args = self.program[pc]
            pc += 1
            if kind in ("unless", "when"):
                expression, target = args
                if ";" in expression:
                    prelude, expression = expression.split(";", 1)
                    effect(prelude)
                if bool(eval_value(expression)) == (kind == "when"):
                    pc = target
            elif kind == "jump":
                pc = args[0]
            elif kind == "label":
                pc = self.labels[args[0]]
            elif kind == "dispatch":
                pc = args[1][eval_value(args[0])]
            elif kind == "return":
                assert registers["rsp"] == 0x10000, registers
                out = eval_value(args[0])
                return (out, writes) if memory_input is None else (out, writes, reads)
            else:
                assert kind == "effect"
                effect(args[0])
        raise AssertionError(("fixture did not return", value, second, self.program))


def reference(shape, value, second):
    if shape in (diamond, "frame"):
        result = {0: 11, 2: 22}.get(value, 33)
        return result, [(0, result), (4, 2)]
    if shape is rotated:
        result = sum(range(value+1))
    elif shape is loop:
        result = 0
        while value:
            value -= 1
            if value == 2:
                continue
            if value == 1:
                break
            result += value
    else:
        assert shape is irreducible
        result = 0
        if not second:
            result += 5
            if not value:
                return result, [(0, result)]
        value -= 1
        while value != 1:
            result += 5
            if not value:
                break
            value -= 1
    return result, [(0, result)]


def check_pages(exe, path, whole, widths):
    expected = body_rows(whole)
    for width in widths:
        n = ceil(len(expected)/width)
        commands = [f"explain detail=full 0x1000 {width}"] + ["next"]*(n-1)
        raw = subprocess.check_output([exe, path, "--session", "--json", "--source-map=full"],
                                      input=("\n".join(commands)+"\n").encode())
        pages = [json.loads(line) for line in raw.splitlines()]
        assert len(pages) == n and all("error" not in page for page in pages), pages
        assert all(page["coverage"] == whole["coverage"] for page in pages), pages
        assert [row for page in pages for row in body_rows(page)] == expected, pages
        assert [page["next"]["skip"] for page in pages[:-1]] == [width*i for i in range(1, n)], pages
        assert pages[-1]["next"] is None and not pages[-1]["limited"], pages


def check_view_order(exe, path):
    queries = {"f": "explain detail=full 0x1000 4096", "s": "explain 0x1000 4096",
               "c": "calls 0x1000 4096", "a": "asm func:0x1000 4096"}

    def answers(order):
        commands = "\n".join(queries[key] for key in order)+"\n"
        raw = subprocess.check_output([exe, path, "--session", "--json", "--source-map=full"],
                                      input=commands.encode())
        result = list(map(json.loads, raw.splitlines()))
        assert len(result) == len(order) and all("error" not in doc for doc in result), result
        for doc in result:
            doc.pop("first_handle", None)
        return result

    whole, brief = answers("fs")
    for order in ("sff", "csf", "asfc", "fsaf"):
        for key, doc in zip(order, answers(order), strict=True):
            if key in ("f", "s"):
                assert doc == (whole if key == "f" else brief), (order, key, doc, whole, brief)
    return whole, brief


def check_guard_view_order(exe, path):
    # A private comparison-and-SETcc guard also follows the shared arms.
    # Compact may put its action on the guard line, while full keeps it separate.
    code = Code(1, 2, 0)
    branches = {0: (1, 5, 6), 1: (5, 8, 3), 5: (7, 8, 6), 7: (8, 8, 2)}
    for block in (0, 1, 7, 8, 5):
        code.mark(str(block))
        if block == 8:
            code.immediate(7, code.value, 2)
            code.edge("result", 4)
            code.registers(0x39, 0, code.value)
            code.emit(0x0f, 0x94, 0xc0)
            code.mark("result")
            code.memory(0x8b, 0, 0)
            code.emit(0xc3)
            continue
        no, yes, compare = branches[block]
        code.store(block+1)
        code.immediate(7, code.value, compare)
        code.edge(str(yes), 4)
        code.edge(str(no))
    write_fixture(path, code.patch())
    whole, _ = check_view_order(exe, path)
    rows = body_rows(whole)
    text = "\n".join(t for t, _ in rows)
    assert text.count("goto L") <= 2 and "al = (eax == ecx);" in text, text
    check_edge_sources(code, rows)


def check_cleanup_view_order(exe, path):
    from test_native_seh import invoice

    code = Code(1, 2, 0)
    code.emit(0x48, 0x83, 0xec, 0x38)
    for i in range(2):
        if i:
            code.emit(0x8b, 0x44, 0x24, 0x20, 0x8d, 0x48, 0x0a)
        code.emit(0x48, 0x89, 0xc2, 0x48, 0x89, 0x44, 0x24, 0x20+8*i)
        code.emit(0x48, 0xc1, 0xea, 0x20, 0x84, 0xd2)
        code.edge(f"early{i}", 4)
    code.emit(0x8b, 0x44, 0x24, 0x28, 0xc1, 0xe0, 2)
    code.mark("cleanup")
    code.emit(0x48, 0x83, 0xc4, 0x38, 0xc3)
    for i in range(2):
        code.mark(f"early{i}")
        code.emit(0xb8, *struct.pack("<i", -101-i))
        code.edge("cleanup")

    # Give the exact frame extent and unwind allocation for the two out-of-line results.
    payload = code.patch()
    data = invoice((), b"", 0)
    data[0x200:0x400] = b"\xcc"*0x200
    data[0x200:0x200+len(payload)] = payload
    struct.pack_into("<II", data, 0x98+136, 0x2000, 12)
    struct.pack_into("<III", data, 0x400, 0x1000, 0x1000+len(payload), 0x2040)
    data[0x440:0x448] = bytes.fromhex("01 04 01 00 04 62 00 00")
    path.write_bytes(data)

    whole, brief = check_view_order(exe, path)
    full_text = "\n".join(t for t, _ in body_rows(whole))
    compact_text = "\n".join(t for t, _ in body_rows(brief))
    assert "goto L" not in full_text and full_text.count("rsp+=$38;") == 1, full_text
    assert all(f"eax=-{value};" in full_text and f"ret [eax=-{value}]" in compact_text
               for value in (101, 102)), (full_text, compact_text)
    check_edge_sources(code, body_rows(whole))
    check_pages(exe, path, whole, (2, 7))


def check_terminal_bridge(exe, path):
    from test_native_query import program

    for shared in (False, True):
        code = Code(1, 2, 0)
        code.zero_test()
        code.edge("bridge", 4)
        if shared:
            code.registers(0x85, code.pointer, code.pointer)
            code.edge("bridge", 5)
        code.emit(0xc3)
        code.mark("bridge")
        code.emit(0xe9, 0, 0, 0, 0)
        raw = code.patch()
        destination = (len(raw)+15)//16*16
        struct.pack_into("<i", raw, len(raw)-4, destination-len(raw))
        image, starts = program([raw, bytes.fromhex("b809000000 c3")])
        assert starts == [0x1000, 0x1000+destination], starts
        path.write_bytes(image)
        whole, _ = check_view_order(exe, path)
        rows = body_rows(whole)
        text = "\n".join(t for t, _ in rows)
        target = 0x1000+code.labels["bridge"]
        actions = [(t, pcs) for t, pcs in rows if "jump_to(" in t]
        assert len(actions) == 1 and target in actions[0][1], rows
        if shared:
            assert f"goto L{target:x}" in text and actions[0][0].startswith(f"L{target:x}:"), text
            assert not code.edge_sources(0x1000).intersection(actions[0][1]), actions
        else:
            assert "goto L" not in text and f"L{target:x}:" not in text, text
            assert actions[0][0].startswith("if") and code.edge_sources(0x1000) <= set(actions[0][1]), actions
        check_pages(exe, path, whole, (1, 3))


def check_annotated_loop_call(exe, path):
    from test_native_call_inputs import add_crt_import, append_unwind
    from test_native_query import program

    for lateral in (False, True):
        code = Code(1, 2, 0)
        code.emit(0x53, 0x56, 0x48, 0x83, 0xec, 0x28)
        code.registers(0x89, 6, 1)
        code.emit(0x48, 0x8b, 0x1d)
        code.data.extend(struct.pack("<i", 0x2160-0x1000-len(code.data)-4))
        if lateral:
            code.registers(0x85, 2, 2)
            code.edge("call", 5)
        code.edge("head")
        code.mark("head")
        code.registers(0x85, 6, 6)
        code.edge("done", 4)
        code.immediate(7, 6, 2)
        code.edge("skip", 4)
        code.mark("call")
        code.emit(0xff, 0xd3)
        code.mark("skip")
        code.immediate(7, 6, 3)
        code.edge("done", 4)
        code.immediate(5, 6, 1)
        code.edge("head")
        code.mark("done")
        code.registers(0x89, 0, 6)
        code.emit(0x48, 0x83, 0xc4, 0x28, 0x5e, 0x5b, 0xc3)
        image, _ = program([code.patch(), b"\xc3"])
        append_unwind(image, ["01060300 0642 0260 0130 0000", "01000000"])
        add_crt_import(image, "kernel32.dll", "GetLastError")
        path.write_bytes(image)

        whole, _ = check_view_order(exe, path)
        rows = body_rows(whole)
        text = "\n".join(t for t, _ in rows)
        call_pc = 0x1000+code.labels["call"]
        sites = [(t.strip(), pcs) for t, pcs in rows if "call(rbx)" in t]
        assert len(sites) == 1 and call_pc in sites[0][1] and "GetLastError" in sites[0][0], rows
        if lateral:
            assert f"goto L{call_pc:x}" in text and not sites[0][0].startswith("if"), text
        else:
            assert "while (" in text and "break;" in text and "goto L" not in text, text
            assert sites[0][0].startswith("if") and call_pc-6 in sites[0][1], sites
            # Observe each call with a single synthetic side effect. Frame
            # adjustment, import loading and the guard's flag producer do not
            # participate in the loop counter or any visible condition.
            observed = []
            for t, pcs in rows:
                line = t.strip()
                if line.startswith(("push(", "pop(", "rsp", "rbx=", "flags=")):
                    continue
                if "call(rbx)" in t:
                    t = t.split("call(rbx)", 1)[0]+"mem32[rdx+$4]=99;"
                observed.append((t, pcs))
            interpreter = Pseudocode(observed)
            for n in range(9):
                count = int(bool(n)) if n<=2 else n-2
                result = 0 if n<=2 else 3
                assert interpreter.evaluate(n, code.argument, 0) == (result, [(4, 99)]*count), (n, text)
        check_pages(exe, path, whole, (2, 5))


def check_private_loop_exits(exe, path):
    for lateral, variant in ((False, 0), (False, 2), (True, 0)):
        code = Code(1, 2, variant)
        code.registers(0x31, 11, 11)
        code.immediate(7, 8, 0)
        code.edge("return", 4)
        code.store(11, 8)
        code.immediate(7, code.value, 1)
        code.edge("suffix", 4)
        code.store(12, 12)
        code.immediate(0, 11, 4)
        if lateral:
            code.immediate(7, code.value, 2)
            code.edge("second", 4)
        code.mark("body")
        code.immediate(7, code.value, 2)
        code.edge("second", 7)
        code.immediate(5, 11, 2)
        code.edge("done")
        code.mark("second")
        code.immediate(7, code.value, 5)
        code.edge("advance", 7)
        code.immediate(5, 11, 1)
        code.edge("done")
        code.mark("advance")
        code.immediate(5, code.value, 3)
        code.immediate(0, 11, 4)
        code.immediate(7, code.value, 10)
        code.edge("done", 4)
        code.edge("body")
        code.mark("done")
        code.memory(0x89, 11, 0)
        code.mark("suffix")
        code.immediate(0, 11, 1)
        code.mark("return")
        code.registers(0x89, 0, 11)
        code.emit(0xc3)
        write_fixture(path, code.patch())

        whole, _ = check_view_order(exe, path)
        rows = body_rows(whole)
        text = "\n".join(t for t, _ in rows)
        if lateral:
            assert f"goto L{0x1000+code.labels['second']:x}" in text, text
        else:
            assert text.count("goto L") == 1 and text.count("break;") == 2, text
            # Only the pre-loop guard may skip to the shared suffix. Both
            # private exits must break without jumping over the other arm.
            assert f"goto L{0x1000+code.labels['suffix']:x};" in text, text
            assert max(len(t)-len(t.lstrip()) for t, _ in rows) <= 3, text
        check_edge_sources(code, rows)
        interpreter = Pseudocode(rows)
        for n in range(20):
            for enabled in (0, 1):
                result, writes = 0, []
                remaining = n
                if enabled:
                    writes.append((8, 11))
                    if remaining != 1:
                        writes.append((12, 12))
                        result = 4
                        second = lateral and remaining == 2
                        while True:
                            if not second and remaining <= 2:
                                result -= 2
                                break
                            second = False
                            if remaining <= 5:
                                result -= 1
                                break
                            remaining -= 3
                            result += 4
                            if remaining == 10:
                                break
                        writes.append((0, result))
                    result += 1
                assert interpreter.evaluate(n, code.argument, enabled) == (result, writes), (n, enabled, text)
        check_pages(exe, path, whole, (2, 7))


def check_lazy_operand(exe, path):
    for lateral in (False, True):
        code = lazy_gate(Code(1, 2, 0), lateral)
        write_fixture(path, code.patch())
        raw = subprocess.check_output([exe, path, "--explain=0x1000", "--detail=full",
                                       "--native-limit=100", "--source-map=full", "--json"])
        answer = json.loads(raw)
        rows = body_rows(answer)
        text = "\n".join(t for t, _ in rows)
        if not lateral:
            assert "&&" in text or "||" in text, text
        check_edge_sources(code, rows)
        interpreter = Pseudocode(rows)
        for first in (0, 1):
            for alternate in (0, 1):
                for value in (0, 1):
                    reads_operand = bool(first or (lateral and alternate))
                    result = 11 if reads_operand and value else 22
                    expected_reads = [8, 0] if reads_operand else [0]
                    actual = interpreter.evaluate(first, 1, alternate, memory_input=value)
                    assert actual == (result, [(0, result)], expected_reads), (actual, text)
        check_pages(exe, path, answer, (2,))


def check_exception_entry(exe, path):
    # A protected common call remains a single action with its own PC.
    # A catch entering one normal arm is a second root for that arm.
    from test_native_seh import invoice

    code = diamond(Code(1, 2, 0), frame=True)
    code.patch()
    site = 0x10a0
    # Protect the actual shared call. Retarget each jump after adding the
    # instruction so the normal-flow topology stays identical.
    join = code.labels["join"]
    code.data[join:join] = b"\xe8"+struct.pack("<i", site-0x1000-join-5)
    code.labels = {name: at+(5 if at>join else 0) for name, at in code.labels.items()}
    code.fixups = [(at+(5 if at>=join else 0), target, cc) for at, target, cc in code.fixups]
    code.patch()
    call = 0x1000+join
    end = 0x1000+len(code.data)
    other = 0x1000+code.labels["other"]
    assert end <= 0x1050
    for catch in (False, True):
        handler = (call, call+5, 1, other) if catch else (call, call+5, 0x1050, 0)
        image = invoice((handler,))
        image[0x200:0x200+len(code.data)] = code.data
        struct.pack_into("<I", image, 0x404, end)
        # ALLOC_SMALL, 0x28 bytes. One slot plus its alignment padding.
        image[0x440:0x448] = bytes.fromhex("19 04 01 00 04 42 00 00")
        path.write_bytes(image)
        def query(*args):
            return json.loads(subprocess.check_output([exe, path, "--json", *args]))
        before = query("--handlers=0x1000")
        target = other if catch else 0x1050
        assert any(int(row["at"], 16) == target for row in before["lines"]), before
        answer = query("--explain=0x1000", "--detail=full", "--source-map=full", "--native-limit=100")
        rows = body_rows(answer)
        text = "\n".join(t for t, _ in rows)
        assert "exception paths not traversed" in answer["scope"], answer
        assert sum("call(" in row and call in sources for row, sources in rows) == 1, rows
        if catch:
            assert "goto L" in text and f"L{other:x}:" in text, text
        else:
            assert "} else" in text and "goto L" not in text, text
        assert query("--handlers=0x1000") == before
        check_pages(exe, path, answer, (2, 5))


def switch_image(path, code, cases):
    from test_native_query import image

    data = image()
    body = code.patch()
    assert len(body) <= 0x200
    data[0x200:0x400] = b"\xcc"*0x200
    data[0x200:0x200+len(body)] = body
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 12)
    struct.pack_into("<III", data, 0x4e0, 0x1000, 0x1000+len(body), 0)
    targets = [0x1000+code.labels[name] for name in cases]
    struct.pack_into(f"<{len(targets)}Q", data, 0x400, *(0x140000000+at for at in targets))
    path.write_bytes(data)
    return targets


def check_switch(exe, path):
    for bypass in (False, True):
        code = Code(1, 8, 0)
        if bypass:
            code.registers(0x85, 2, 2)
            code.edge("lookup", 4)
        code.emit(0x48, 0x83, 0xf9, 2)  # unsigned bound on the actual 64-bit index
        code.edge("default", 7)
        code.mark("lookup")
        code.emit(0x48, 0x8d, 0x05)
        code.data.extend(struct.pack("<i", 0x2000-0x1000-len(code.data)-4))
        jump = 0x1000+len(code.data)
        code.emit(0xff, 0x24, 0xc8)
        code.mark("case0")
        code.registers(0x85, 2, 2)
        code.edge("alternate", 5)
        code.store(11)
        code.edge("join")
        code.mark("case1")
        code.store(22)
        code.edge("join")
        code.mark("join")
        code.emit(0xc3)
        code.mark("alternate")
        code.store(33)
        code.edge("join")
        code.mark("default")
        code.store(44)
        code.edge("join")
        targets = switch_image(path, code, ("case0", "case1", "case1"))

        def query(where, n=100):
            return json.loads(subprocess.check_output([exe, path, "--explain="+where, "--detail=full",
                "--json", "--source-map=full", f"--native-limit={n}"]))

        answer = query("0x1000")
        rows = body_rows(answer)
        text = "\n".join(t for t, _ in rows)
        if bypass:
            assert "alternate entry" in answer["scope"] and "switch (" not in text, answer
        else:
            assert "switch (" in text and "possible targets" not in text, answer
            assert "case 0:" in text and "case [1..2]:" in text, text
            assert text.count("goto L") < 4, text
            assert set(re.findall(r"\bgoto (L[0-9a-f]+);", text)) <= set(
                re.findall(r"^\s*(L[0-9a-f]+):", text, re.MULTILINE)), text
            for index, at in enumerate(targets):
                selected = query(f"{jump:#x}[{index}]", 1)
                assert int(selected["lines"][0]["at"], 16) == at, selected
            interpreter = Pseudocode(rows)
            for index in range(5):
                for selector in (0, 1):
                    _, writes = interpreter.evaluate(index, 1, selector)
                    expected = {0: (33 if selector else 11), 1: 22, 2: 22}.get(index, 44)
                    assert writes == [(0, expected)], (writes, text)
            check_pages(exe, path, answer, (1, 4))


def check_multipage_switch(exe, path):
    code = Code(1, 8, 0)
    slots = [f"case{i}" for i in range(11)]
    code.emit(0x48, 0x83, 0xf9, len(slots))
    code.edge("default", 7)
    code.emit(0x48, 0x8d, 0x05)
    code.data.extend(struct.pack("<i", 0x2000-0x1000-len(code.data)-4))
    jump = 0x1000+len(code.data)
    code.emit(0xff, 0x24, 0xc8)
    for i, name in enumerate(slots):
        code.mark(name)
        code.store(i+1)
        code.edge("join")
    code.mark("join")
    code.emit(0xc3)
    code.mark("default")
    code.store(63)
    code.edge("join")
    switch_image(path, code, [*slots, slots[-1]])
    raw = subprocess.check_output([exe, path, "--explain=0x1000", "--detail=full", "--json",
                                   "--source-map=full", "--native-limit=100"])
    answer = json.loads(raw)
    rows = body_rows(answer)
    text = "\n".join(t for t, _ in rows)
    assert text.count("switch (") == 1 and text.count("case ") == len(slots), text
    assert "case [10..11]:" in text and "goto L" not in text, text
    assert sum(jump in source and "switch (" in row for row, source in rows) == 1, rows
    interpreter = Pseudocode(rows)
    for index in range(len(slots)+2):
        _, writes = interpreter.evaluate(index, 1, 0)
        expected = min(index+1, len(slots)) if index<=len(slots) else 63
        assert writes == [(0, expected)], (index, writes, text)
    check_pages(exe, path, answer, (2, 4, 9))


def check_external_switch(exe, path):
    from test_native_switch_closure import cold_frame, emit

    code = Code(1, 2, 0)
    code.emit(0x53, 0x48, 0x83, 0xec, 0x20)
    code.registers(0x85, 9, 9)
    code.edge("ordinary", 5)
    code.immediate(7, 1, 4)
    code.edge("external", 7)
    code.registers(0x89, 0, 1)
    code.emit(0x48, 0x8d, 0x15)
    code.data.extend(struct.pack("<i", 0x1000-len(code.data)-4))
    code.emit(0x48, 0x63, 0x04, 0x82, 0x48, 0x01, 0xd0)
    dispatch = 0x1000+len(code.data)
    code.emit(0xff, 0xe0)
    code.mark("ordinary")
    code.registers(0x31, 0, 0)
    code.edge("restore")
    for case, value in ((0, 11), (3, 14), (4, 15)):
        code.mark(f"arm{case}")
        code.emit(0xb8, value, 0, 0, 0)
        code.edge("restore")
    code.mark("restore")
    code.emit(0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3)
    code.labels["external"] = 0x90
    raw = code.patch()
    assert len(raw) <= 0x80
    image = cold_frame()
    image[0x200:0x280] = b"\xcc"*0x80
    image[0x200:0x200+len(raw)] = raw
    slots = ("arm0", "external", "external", "arm3", "arm4")
    struct.pack_into("<5i", image, 0x400, *(code.labels[slot]-0x1000 for slot in slots))
    emit(image, 0x90, "b8 4d000000 48 83 c4 20 5b c3")
    path.write_bytes(image)

    whole, _ = check_view_order(exe, path)
    rows = body_rows(whole)
    text = "\n".join(t for t, _ in rows)
    assert "case [1..2]: /* +0x1090 */" in text and "goto L" not in text, text
    assert [(t.strip(), pcs) for t, pcs in rows if t.strip() == "jump_to(image+0x1090);"] == [
        ("jump_to(image+0x1090);", (dispatch,))], rows
    assert "exception paths not traversed" in whole["scope"], whole
    observed = []
    for t, pcs in rows:
        line = t.strip()
        if line.startswith(("push(", "pop(", "rsp", "flags=cmp(", "rdx=image", "rax=i32", "rax,flags=")):
            continue
        if "jump_to(image+0x1090);" in t:
            if line.startswith("if"):
                assert line.startswith("if(!(CF || ZF))"), line
                t = "if(ecx>4) return 77;"
            else:
                t = "return 77;"
        observed.append((t, pcs))
    interpreter = Pseudocode(observed)
    for n, result in enumerate((11, 77, 77, 14, 15, 77, 77)):
        assert interpreter.evaluate(n, code.argument, 0) == (result, []), (n, text)
    check_pages(exe, path, whole, (1, 4, 7))

    # A non-executable slot target cannot enter the lexical switch.
    struct.pack_into("<i", image, 0x408, 0x2100-0x2000)
    path.write_bytes(image)
    raw = subprocess.check_output([exe, path, "--explain=0x1000", "--detail=full",
                                   "--native-limit=100", "--source-map=full", "--json"])
    denied = json.loads(raw)
    assert denied["coverage"]["unresolved"] and all("case " not in t for t, _ in body_rows(denied)), denied


def check(exe, root):
    for suffix, argument, pointer in (("dll", 1, 2), ("so", 7, 6)):
        path = root / ("regions."+suffix)
        for shape in (diamond, "frame", loop, rotated, irreducible, unknown):
            for variant in (0, 1, 2):
                code = Code(argument, pointer, variant)
                if shape == "frame":
                    diamond(code, frame=True)
                else:
                    shape(code)
                write_fixture(path, code.patch())
                options = ["--explain=0x1000", "--detail=full", "--native-limit=4096", "--json"]
                raw = subprocess.check_output([exe, path, *options, "--source-map=full"])
                answer = json.loads(raw)
                rows = body_rows(answer)
                text = "\n".join(t for t, _ in rows)
                if shape is unknown:
                    assert "unresolved indirect jump" in answer["scope"] and "goto L" in text, text
                    continue
                assert not answer["limited"] and not answer.get("src_truncated"), answer
                assert set(re.findall(r"\bgoto (L[0-9a-f]+);", text)) <= set(
                    re.findall(r"^\s*(L[0-9a-f]+):", text, re.MULTILINE)), text
                if shape in (diamond, "frame"):
                    assert "} else if" in text and "goto L" not in text, text
                    assert text.count("+=$28") == (shape == "frame"), text
                    landing = f"L{0x1000+code.labels['join']:x}:"
                    assert any(t.strip() == landing and pcs for t, pcs in rows), rows
                if shape in (loop, rotated):
                    assert "while" in text and "break;" in text and "goto L" not in text, text
                if shape is irreducible:
                    assert "goto L" in text, text
                else:
                    check_edge_sources(code, rows)
                oracle = Pseudocode(rows)
                for value in range(9):
                    for second in (0, 1):
                        if shape is irreducible and second and not value:
                            continue
                        actual = oracle.evaluate(value, argument, second)
                        expected = reference(shape, value, second)
                        assert actual == expected, (suffix, shape, variant, value, second, actual, expected, text)
                if variant in (0, 2) and shape is not irreducible:
                    check_pages(exe, path, answer, (1, 3, 7))
                if variant == 1 and shape is diamond:
                    unmapped = json.loads(subprocess.check_output([exe, path, *options]))
                    assert [line["text"] for line in unmapped["lines"]] == [line["text"] for line in answer["lines"]]
    check_exception_entry(exe, root / "eh-regions.dll")
    check_guard_view_order(exe, root / "guard-view-order.dll")
    check_cleanup_view_order(exe, root / "cleanup-view-order.dll")
    check_terminal_bridge(exe, root / "terminal-bridge.dll")
    check_annotated_loop_call(exe, root / "annotated-loop-call.dll")
    check_private_loop_exits(exe, root / "private-loop-exits.dll")
    check_lazy_operand(exe, root / "lazy-regions.dll")
    check_switch(exe, root / "switch-regions.dll")
    check_multipage_switch(exe, root / "large-switch-regions.dll")
    check_external_switch(exe, root / "external-switch-regions.dll")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
    print("[PASS] ordered regions, branch polarity and shared effects on PE64 and ELF, independent paging")
