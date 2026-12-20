"""Score visible direct call expressions and independently known operand constants."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
import json
from pathlib import Path
import re


LABEL = r"[\w:$~](?:[\w:$~!.]|<\.\.\.>)*"
# Keep symbolic overloads inside the callee token. Accept punctuation
# only after the C++ operator keyword, never after an ordinary variable.
OPERATOR = (r"(?:\[\]|\(\)|<=>|->\*?|\+\+|--|&&|\|\||<<=?|>>=?|"
            r"[+\-*/%&|^!<>=]=?|[~,]| (?:new|delete)(?:\[\])?)")
# Demangling can retain an ABI tag before the compact template marker.
# Do not consume an arbitrary subscript or a comparison after the name.
ABI_TAG = r"\[abi:[a-zA-Z_0-9]+\]"
# A demangler may separate a punctuation operator from its template
# marker to distinguish e.g. operator< <...> from a shift.
OPERATOR_NAME = rf"(?:{LABEL}::)?\boperator{OPERATOR}(?:{ABI_TAG})*(?: ?<\.\.\.>)?"
DFA_NAME = rf"(?:{OPERATOR_NAME}|{LABEL}(?:{ABI_TAG})*(?:<\.\.\.>)?)"
WRITTEN_SLOT = re.compile(r"^(?P<reg>(?:r|e)?[cd]x|[cd]l|[cd]h|r[89][dwb]?)\s*=(?!=)")
REGISTER_SLOT = dict.fromkeys(("rcx", "ecx", "cx", "cl"), 0)
REGISTER_SLOT.update(dict.fromkeys(("rdx", "edx", "dx", "dl"), 1))
REGISTER_SLOT.update(dict.fromkeys(("r8", "r8d", "r8w", "r8b"), 2))
REGISTER_SLOT.update(dict.fromkeys(("r9", "r9d", "r9w", "r9b"), 3))


def expression_args(text, opening):
    """Split one parenthesized invocation without splitting nested expressions."""
    closing = {"(": ")", "[": "]", "{": "}"}
    expected = [")"]
    parts = []
    start = opening + 1
    i = start
    while i < len(text):
        ch = text[i]
        if text.startswith("/*", i):
            end = text.find("*/", i + 2)
            if end < 0:
                return None
            i = end + 2
            continue
        if ch in ('"', "'"):
            quote = ch
            i += 1
            while i < len(text) and text[i] != quote:
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                return None
        elif ch in closing:
            expected.append(closing[ch])
        elif ch == expected[-1]:
            expected.pop()
            if not expected:
                if parts or text[start:i].strip():
                    parts.append(text[start:i].strip())
                return parts, i + 1
        elif ch == "," and len(expected) == 1:
            parts.append(text[start:i].strip())
            start = i + 1
        i += 1
    return None


def arguments(invocation):
    # A callee can have a cast, an indirect expression, or an operator() name
    # before its own argument list. The invocation ends at the final list.
    text = without_comments(invocation).rstrip()
    opening = text.find("(")
    while opening >= 0:
        parsed = expression_args(text, opening)
        if parsed is None:
            return None
        if parsed[1] == len(text):
            return parsed[0]
        opening = text.find("(", parsed[1])
    return None


DFA_START = re.compile(
    rf"(?P<bare>\bsub_(?P<sub>[0-9a-fA-F]+))\s*\("
    rf"|(?P<address>\+0x(?P<rva>[0-9a-fA-F]+)\s*->\s*{DFA_NAME}(?:\(\))?)\s*\("
    rf"|(?P<literal>{DFA_NAME}(?:\(\))?)\s*\("
)
DFA_MACHINE_CALL = re.compile(r"\bcall\s*(?:\(\s*)?\+0x([0-9a-fA-F]+)\b")
DFA_ADDRESS_COMMENT = re.compile(r"(?:\.[a-z][a-z0-9_]*)?\s*/\*\s*\+0x([0-9a-fA-F]+)\s*\*/")
DFA_PHYSICAL_INPUTS = re.compile(r"\[\s*in\b|/\*\s*in\b")
C_COMMENTS = re.compile(r"""("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')|/\*.*?\*/|//[^\r\n]*""", re.DOTALL)


def without_comments(text):
    return C_COMMENTS.sub(lambda match: match[1] or " ", text)


def visible_forms(line):
    """Find complete ordered calls and separate assembly-style snapshots."""
    machine = []
    complete = []
    scan = C_COMMENTS.sub(lambda match: " " * len(match[0]), line)
    for match in DFA_MACHINE_CALL.finditer(scan):
        if DFA_PHYSICAL_INPUTS.search(line, match.end()):
            kind = "physical_evidence"
        elif "[" in scan[match.end():] or "(" in match[0]:
            kind = "snapshot"
        else:
            kind = "raw"
        machine.append((int(match[1], 16), kind))
    for match in DFA_START.finditer(scan):
        parsed = expression_args(line, match.end() - 1)
        if not parsed:
            continue
        args, end = parsed
        comment = DFA_ADDRESS_COMMENT.match(line, end)
        rva = match["sub"] or match["rva"] or (comment[1] if comment else None)
        if not rva:
            continue
        prefix = line[:match.start()]
        if re.search(r"\bcall\s*\(?\s*$", prefix) or match["literal"] == "call":
            continue
        complete.append((int(rva, 16), len(args), line[match.start():end]))
    return machine, complete


TOKEN = re.compile(
    r'''"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|[\w$]+|::|->|<=|>=|==|!=|&&|\|\||\S'''
)


def display_key(text):
    return " ".join(TOKEN.findall(without_comments(text)))


def enough_occurrences(body, key, required):
    # A separator can end one expression and begin the next one. Never
    # reuse an actual token or match only a suffix of a function name.
    needle = f" {key} "
    start = 0
    for _ in range(required):
        pos = body.find(needle, start)
        if pos < 0:
            return False
        start = pos + len(needle) - 1
    return True


def get_records(path):
    result = {}
    with path.open(encoding="utf-8") as source:
        for row in map(json.loads, source):
            if row[0] in result or row[0] < 0:
                raise ValueError(f"Invalid or duplicate entry in {path}: {row[0]}")
            result[row[0]] = row[1:]
    return result


def index_record(record, tool):
    status, raw, text, rendered = record
    internal = defaultdict(list)
    visible = defaultdict(list)
    hidden = defaultdict(list)
    diagnostics = Counter()
    for site, target, extra in raw:
        internal[site].append((target, extra))
    if status != "ok":
        return status, internal, visible, hidden, diagnostics

    body = f" {display_key(text)} "
    count_candidates = Counter(display_key(invocation) for _, _, _, invocation in rendered if invocation)
    verified = {key for key, count in count_candidates.items() if key and enough_occurrences(body, key, count)}
    for site, target, ir_arity, invocation in rendered:
        key = display_key(invocation)
        args = arguments(invocation)
        if key not in verified or args is None:
            hidden[site].append((target, ir_arity))
            if target is not None:
                diagnostics["unverified_display"] += 1
            continue
        # Width casts and label assignments remain one argument. A disagreement
        # uses the text count and stays visible as a distinct diagnostic.
        if len(args) != ir_arity:
            diagnostics["display_ir_count_disagreement"] += 1
        visible[site].append((target, args, invocation))
    if tool != "dfa":
        diagnostics["direct_ir_without_markup"] = sum(
            1 for site, target, _ in raw if target is not None and site not in visible)
    return status, internal, visible, hidden, diagnostics


def display_integer(expr, slot_bits=None):
    """Recognize literal integers with common C and DFA integer casts."""
    expr = without_comments(expr).strip()
    written = WRITTEN_SLOT.match(expr)
    write_bits = None
    if written:
        register = written["reg"]
        if register.startswith("e") or register.endswith("d") and register[1:2].isdigit():
            write_bits = 32
        elif register.endswith(("b", "l", "h")):
            write_bits = 8
        elif register.endswith("w") or len(register) == 2 and register.endswith("x"):
            write_bits = 16
        else:
            write_bits = 64
        if slot_bits and slot_bits > write_bits and write_bits < 32:
            return None
        expr = expr[written.end():].strip()
    casts = []
    while True:
        cast = re.match(r"([iu])(8|16|32|64)\((.*)\)$", expr, flags=re.DOTALL)
        if cast:
            casts.append((cast[1] == "i", int(cast[2])))
            expr = cast[3].strip()
            continue
        c_cast = re.match(
            r"\(\s*(?:(?:(signed|unsigned)\s+)?__int(8|16|32|64)|"
            r"(u?int)(8|16|32|64)_t)\s*\)\s*(.+)$", expr, flags=re.DOTALL)
        if c_cast:
            signed = c_cast[3] == "int" if c_cast[3] else c_cast[1] != "unsigned"
            casts.append((signed, int(c_cast[2] or c_cast[4])))
            expr = c_cast[5].strip()
            continue
        if expr.startswith("("):
            parsed = expression_args(expr, 0)
            if parsed is not None and len(parsed[0]) == 1 and parsed[1] == len(expr):
                expr = parsed[0][0].strip()
                continue
        break
    if re.fullmatch(r"[+-]?(?:0[xX][0-9a-fA-F]+|0[bB][01]+|[0-9]+)[uUlLiI0-9]*", expr):
        digits = re.sub(r"(?i)(?:ui64|i64|ull|llu|ll|ul|lu|u|l)$", "", expr)
        try:
            value = int(digits, 0)
        except ValueError:
            return None
        for signed, bits in reversed(casts):
            value &= (1 << bits) - 1
            if signed and value & (1 << (bits - 1)):
                value -= 1 << bits
        if write_bits:
            value &= (1 << write_bits) - 1
        return value
    return None


def call_status(record, site, truth, tool):
    state, internal, visible, hidden, _ = record
    if state != "ok":
        return state, []
    target = truth["target"]
    rows = visible.get(site, [])
    if not rows:
        if tool == "dfa":
            raw = internal.get(site, ())
            if any(t == target and state == "physical_evidence" for t, state in raw):
                return "physical_evidence", []
            if any(t == target and state == "snapshot" for t, state in raw):
                return "snapshot", []
            if any(t == target for t, _ in raw):
                return "raw_transfer", []
            if raw:
                return "wrong_raw_target", []
        elif hidden.get(site) or internal.get(site):
            return "ir_only", []
        return "no_visible_call", []
    truths = {(t, len(args)) for t, args, _ in rows}
    if len(truths) != 1:
        return "conflicting_display", []
    shown_target, count = next(iter(truths))
    if shown_target != target:
        return "unresolved_target" if shown_target is None else "wrong_target", []
    if truth["stratum"] in ("variadic", "possible_hidden", "other_types"):
        return "visible_uncertain_abi", rows
    if truth["stratum"] == "integer" and not truth["consistent_registers"]:
        state = ("visible_source_count" if count == len(truth["params"])
                 else "visible_differs_from_source_count")
        return state, rows
    if any((m := WRITTEN_SLOT.match(value)) and
           REGISTER_SLOT.get(m["reg"]) != index for _, args, _ in rows
           for index, value in enumerate(args)) and tool == "dfa":
        return "wrong_slot_order", rows
    expected = len(truth["params"])
    return ("correct" if count == expected else "under_arity" if count < expected else "over_arity",
            rows)


def constant_results(rows, truth):
    for position, register in enumerate(truth["expected_registers"]):
        width = truth["params"][position][1]
        known = truth["registers"].get(str(register), {}).get("constant")
        if known is None or width not in (1, 2, 4, 8):
            continue
        if not rows or any(len(args) <= position for _, args, _ in rows):
            yield position, "unshown"
            continue
        found = set()
        for _, args, _ in rows:
            written = WRITTEN_SLOT.match(args[position])
            if written and REGISTER_SLOT.get(written["reg"]) != position:
                found.add("wrong_slot")
                continue
            value = display_integer(args[position], width * 8)
            if value is None:
                found.add("unresolved")
                continue
            mask = (1 << (width * 8)) - 1
            found.add("correct" if value & mask == known & mask else "wrong")
        yield position, next(iter(found)) if len(found) == 1 else "conflicting_display"


def score(truth, records, tool):
    counts = defaultdict(Counter)
    constants = defaultdict(Counter)
    targets = defaultdict(lambda: defaultdict(Counter))
    details = {}
    indexed = {entry: index_record(record, tool) for entry, record in records.items()}
    diagnostics = Counter()
    for record in indexed.values():
        diagnostics.update(record[-1])
    entries = {row["caller"] for row in truth.values()}
    if entries - set(indexed):
        raise ValueError(f"Query coverage misses {len(entries - set(indexed))} verified callers")
    for ip, row in truth.items():
        strict = row["stratum"] == "integer" and row["strict_registers"]
        strata = [row["stratum"]]
        if row["stratum"] == "integer" and row["consistent_registers"]:
            strata.append("historical_integer")
        if strict:
            strata.append("historical_strict")
        if row["stratum"] == "integer" and not row["consistent_registers"]:
            strata.append("integer_conflicting_locations")
        status, visible = call_status(indexed[row["caller"]], int(ip), row, tool)
        positions = dict(constant_results(visible, row)) if row["stratum"] not in (
            "possible_hidden", "variadic", "other_types") and row["consistent_registers"] else {}
        if status != "correct" or any(v != "correct" for v in positions.values()):
            details[ip] = [status, positions, [expr for _, _, expr in visible]]
        for stratum in strata:
            counts[stratum][status] += 1
            constants[stratum].update(positions.values())
            if stratum in ("historical_strict", "historical_integer"):
                targets[stratum][row["target"]][status] += 1
    # Claimed calls outside compiler-verified truth stay unverified. They may
    # include real calls omitted from DWARF and do not establish false positives.
    verified = {(row["caller"], int(ip)) for ip, row in truth.items()}
    diagnostics["visible_direct_outside_truth"] = sum(
        1 for entry, (_, _, rendered, _, _) in indexed.items()
        for ip, calls in rendered.items()
        if (entry, ip) not in verified and any(target is not None for target, _, _ in calls))
    target_summary = {}
    for stratum, data in targets.items():
        rows = list(data.values())
        target_summary[stratum] = {
            "targets": len(rows),
            "any_correct": sum(row["correct"] != 0 for row in rows),
            "all_correct": sum(row["correct"] == row.total() for row in rows),
            "macro_accuracy": sum(row["correct"] / row.total() for row in rows) / len(rows),
        }
    return dict(calls=counts, constants=constants, targets=target_summary,
                diagnostics=diagnostics, details=details)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("truth", type=Path)
    cli.add_argument("records", type=Path)
    cli.add_argument("tool", choices=("dfa", "ida", "ghidra"))
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    truth = json.loads(args.truth.read_text(encoding="utf-8"))
    records = get_records(args.records)
    if "entries" in truth and list(records) != truth["entries"]:
        raise ValueError("Query order or coverage differs from the recorded PE entries")
    report = score(truth["sites"], records, args.tool)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "details"}, indent=2))


if __name__ == "__main__":
    main()
