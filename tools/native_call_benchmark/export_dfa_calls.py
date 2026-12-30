"""Read the regular explain view and associate its visible calls with instructions."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess

import capstone
from capstone.x86 import X86_INS_JMP, X86_OP_IMM
import pefile

from ground_truth import call_target
from score import C_COMMENTS, DFA_NAME, DFA_PHYSICAL_INPUTS, expression_args, visible_forms


PAGE_TARGET_NAME = re.compile(rf"(\+0x[0-9a-fA-F]+)\s*->\s*{DFA_NAME}")
EXPORT_IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_]*"
NAMED_RAW = re.compile(rf"\bcall(?P<separator>\s*\(\s*|\s+)(?P<name>{EXPORT_IDENTIFIER})"
                       r"(?![\w:$~!.<>@-])")
NAMED_INVOCATION = re.compile(rf"(?<![\w:$~.<>@-])(?P<name>{EXPORT_IDENTIFIER})\s*\(")


def unique_export_targets(pairs):
    by_name = defaultdict(list)
    by_address = defaultdict(list)
    for name, address in pairs:
        by_name[name].append(address)
        by_address[address].append(name)
    return {name: addresses[0] for name, addresses in by_name.items()
            if len(addresses) == len(by_address[addresses[0]]) == 1
            and re.fullmatch(EXPORT_IDENTIFIER, name)}


def named_export_matches(line, names):
    if not names or "\n" in line or "\r" in line:
        return [], []
    scan = C_COMMENTS.sub(lambda match: " " * len(match[0]), line)
    if any(marker in scan for marker in ("/*", "*/", '"', "'")):
        return [], []
    raw = list(NAMED_RAW.finditer(scan))
    starts = {match.start("name") for match in raw}
    invocations = []
    for match in NAMED_INVOCATION.finditer(scan):
        name = match["name"]
        start = match.start("name")
        if start in starts or name not in names:
            continue
        if start > 1 and scan[start - 1] == "!" and re.match(r"[\w.-]", scan[start - 2]):
            continue
        invocation = expression_args(line, match.end() - 1)
        if invocation is not None:
            args, end = invocation
            invocations.append((names[name], len(args), line[match.start():end]))
    return raw, invocations


def named_export_forms(line, names):
    """Read a single exact exported identifier when the body omits its numeric address."""
    raw, invocations = named_export_matches(line, names)
    if len(raw) + len(invocations) != 1:
        return [], []
    if invocations:
        return [], invocations
    match = raw[0]
    target = names.get(match["name"])
    if target is None:
        return [], []
    if DFA_PHYSICAL_INPUTS.search(line, match.end()):
        kind = "physical_evidence"
    elif "[" in match.string[match.end():] or "(" in match["separator"]:
        kind = "snapshot"
    else:
        kind = "raw"
    return [(target, kind)], []


def same_row(before, after):
    # Each page can expand a symbol that the full body abbreviated by RVA.
    # Permit only the optional name to differ, preserving target and arguments.
    return PAGE_TARGET_NAME.sub(r"\1", before).strip() == PAGE_TARGET_NAME.sub(r"\1", after).strip()


def ordered_terms(line, machine, complete, names=None):
    """Accept only separate, left-to-right short-circuit operands."""
    head = re.match(r"\s*(?:L[0-9a-f]+:\s*)?if\b\s*", line)
    if not head or len(machine) + len(complete) > 16:
        return None
    tail = line[head.end():].strip()
    if tail.endswith("{"):
        condition = tail[:-1]
    elif tail.startswith("("):
        parsed = expression_args(tail, 0)
        if not parsed or len(parsed[0]) != 1:
            return None
        condition = parsed[0][0]
    else:
        return None
    if re.search(r"""[?"']|operator\s*(?:&&|\|\|)""", condition):
        return None
    terms, numeric_raw, numeric_complete = [], [], []
    # Every named token must belong to a single operand. Do not credit
    # nested calls or a separate action after the closing parenthesis.
    outstanding = sum(map(len, named_export_matches(line, names)))
    # A call with a displayed address can also spell an export name.
    # Prefer the numeric form within that operand, not across the row.
    scan = C_COMMENTS.sub(lambda match: " " * len(match[0]), condition)
    start = 0
    for separator in re.finditer(r"&&|\|\||\Z", scan):
        if not scan[start:separator.start()].strip():
            return None
        piece = condition[start:separator.start()]
        start = separator.end()
        raw, rendered = visible_forms(piece)
        if len(raw) + len(rendered) > 1:
            return None
        named_raw, named_complete = named_export_forms(piece, names)
        if named_raw or named_complete:
            outstanding -= 1
            if raw or rendered:
                if not rendered or not named_complete or rendered[0][:2] != named_complete[0][:2]:
                    return None
                if re.sub(r"^\+0x[\da-fA-F]+\s*->\s*", "", rendered[0][2]) != named_complete[0][2]:
                    return None
        if raw or rendered:
            numeric_raw.extend(raw)
            numeric_complete.extend(rendered)
        else:
            raw, rendered = named_raw, named_complete
        if raw or rendered:
            terms.append((raw or rendered)[0])
    if outstanding or len(terms) > 16 or numeric_raw != machine or numeric_complete != complete:
        return None
    return terms


def row_calls(line, names):
    machine, complete = visible_forms(line)
    numeric = len(machine) + len(complete)
    if numeric > 1 or (names and ("&&" in line or "||" in line)):
        terms = ordered_terms(line, machine, complete, names)
        if terms and len(terms) > 1:
            return ([term for term in terms if len(term) == 2],
                    [term for term in terms if len(term) == 3], len(terms) - numeric, terms)
        # A rejected mixed expression cannot use the first E8 as a
        # fallback for its sole numeric target.
        if terms is None and numeric == 1 and any(named_export_matches(line, names)):
            return None
    if numeric:
        return machine, complete, 0, None
    machine, complete = named_export_forms(line, names)
    if machine or complete:
        return machine, complete, 1, None
    return None


class CallAnchors:
    def __init__(self, binary, unique_names=False):
        self.pe = pefile.PE(str(binary), fast_load=True)
        self.pe.parse_data_directories([0, 3] if unique_names else [3])
        self.ranges = {item.struct.BeginAddress: item.struct.EndAddress
                       for item in getattr(self.pe, "DIRECTORY_ENTRY_EXCEPTION", [])}
        text = next(s for s in self.pe.sections if s.Name.rstrip(b"\0") == b".text")
        self.start = text.VirtualAddress
        self.end = self.start + text.Misc_VirtualSize
        self.disassembler = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_64)
        self.disassembler.detail = True
        exports = getattr(getattr(self.pe, "DIRECTORY_ENTRY_EXPORT", None), "symbols", [])
        self.export_names = unique_export_targets(
            (entry.name.decode("ascii", errors="replace"), entry.address)
            for entry in exports if entry.name and not entry.forwarder and self.start <= entry.address < self.end)

    def direct_call(self, insn):
        if (insn.operands and insn.operands[0].type == X86_OP_IMM
                and call_target(self.pe, insn.address) == insn.operands[0].imm):
            return insn.address
        return None

    def source_call(self, entry, sources, target):
        """Require a single, independently decoded direct call on the row."""
        end = self.ranges.get(entry)
        if not end or not isinstance(sources, list) or not 0 < len(sources) <= 512:
            return None
        found = None
        start = entry
        for pc in sources:
            if type(pc) is not int or not start <= pc < end:
                return None
            data = self.pe.get_data(pc, min(15, end - pc))
            insn = next(self.disassembler.disasm(data, pc, count=1), None)
            if insn is None:
                return None
            start = pc + insn.size
            if insn.group(capstone.CS_GRP_CALL):
                if found is not None or self.direct_call(insn) != pc or call_target(self.pe, pc) != target:
                    return None
                found = pc
        return found

    def call(self, anchor, next_anchor):
        """Find a direct call before another transfer or claimed display row."""
        if not self.start <= anchor < self.end:
            return None
        stop = min(next_anchor, self.end, anchor + 256)
        code = self.pe.get_data(anchor, stop - anchor)
        for insn in self.disassembler.disasm(code, anchor):
            if insn.group(capstone.CS_GRP_CALL):
                return self.direct_call(insn)
            if (insn.group(capstone.CS_GRP_JUMP) or insn.group(capstone.CS_GRP_BRANCH_RELATIVE)
                    or insn.group(capstone.CS_GRP_RET) or insn.group(capstone.CS_GRP_INT)
                    or insn.group(capstone.CS_GRP_IRET) or insn.mnemonic in ("ud2", "hlt", "syscall")):
                return None
        return None

    def unique_linear_call(self, anchor, next_anchor, entry):
        end = self.ranges.get(entry)
        if end is None or not entry <= anchor < end:
            return None
        stop = min(next_anchor, end, anchor + 256)
        code = self.pe.get_data(anchor, stop - anchor)
        first = None
        for insn in self.disassembler.disasm(code, anchor):
            if insn.group(capstone.CS_GRP_CALL):
                if first is not None:
                    return None
                first = self.direct_call(insn)
                if first is None:
                    return None
            elif (insn.group(capstone.CS_GRP_JUMP) or insn.group(capstone.CS_GRP_BRANCH_RELATIVE)
                  or insn.group(capstone.CS_GRP_RET) or insn.group(capstone.CS_GRP_INT)
                  or insn.group(capstone.CS_GRP_IRET) or insn.mnemonic in ("ud2", "hlt", "syscall")):
                break
        return first

    def folded_calls(self, anchor, entry, other_rows, count=1, follow_call=False):
        """Each path must see a prefix of the same ordered physical calls."""
        end = self.ranges.get(entry)
        if end is None:
            return None
        seen = set()
        owners = {}
        calls = [None] * count
        pending = [(anchor, 0, frozenset())]
        while pending:
            address, ordinal, path = pending.pop()
            if address in path:
                return None
            if (address, ordinal) in seen or (address != anchor and address in other_rows):
                continue
            if not entry <= address < end or len(seen) == 64:
                return None
            seen.add((address, ordinal))
            code = self.pe.get_data(address, min(15, end - address))
            insn = next(self.disassembler.disasm(code, address, count=1), None)
            if insn is None:
                return None
            if count > 1:
                path = path | {address}
                if any(owners.setdefault(i, address) != address for i in range(address, address + insn.size)):
                    return None
            if insn.group(capstone.CS_GRP_CALL):
                call = self.direct_call(insn)
                if call is None or ordinal >= count or calls[ordinal] not in (None, call):
                    return None
                calls[ordinal] = call
                if count > 1:
                    pending.append((address + insn.size, ordinal + 1, path))
                elif follow_call:
                    pending.append((address + insn.size, 0, path))
                continue
            if insn.group(capstone.CS_GRP_JUMP):
                if not insn.operands or insn.operands[0].type != X86_OP_IMM:
                    return None
                pending.append((insn.operands[0].imm, ordinal, path))
                if insn.id == X86_INS_JMP:
                    continue
            elif (insn.group(capstone.CS_GRP_RET) or insn.group(capstone.CS_GRP_INT)
                    or insn.group(capstone.CS_GRP_IRET) or insn.mnemonic in ("ud2", "hlt", "syscall")):
                continue
            elif count > 1 and insn.group(capstone.CS_GRP_BRANCH_RELATIVE):
                return None
            pending.append((address + insn.size, ordinal, path))
        return calls if None not in calls and len(set(calls)) == count else None


class Session:
    def __init__(self, executable, binary, error_log, compact=False, source_map=False):
        mode = "--session" if compact else "--session=full"
        self.source_map = source_map
        options = ["--source-map"] if source_map else []
        self.process = subprocess.Popen([str(executable), str(binary), mode, "--json=v1", "--gpu=off", *options],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=error_log)

    def query(self, entry, limit, skip):
        command = f"explain rva:{entry:x} {limit} {skip}"
        self.process.stdin.write((command + "\n").encode("ascii"))
        self.process.stdin.flush()
        return json.loads(self.process.stdout.readline())

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        if self.process.wait(timeout=30):
            raise RuntimeError("DFA session returned an error")


def body(response):
    return [line for item in response.get("lines", []) for line in item["text"].splitlines()]


def source_rows(page):
    # A statement can span blocks, including blocks at lower RVAs.
    # Coordinates identify instructions, never an execution order.
    rows = {}
    offset = 0
    for item in page.get("lines", []):
        count = len(item["text"].splitlines())
        sources = item.get("src")
        if isinstance(sources, list) and len(sources) == count:
            for i, values in enumerate(sources):
                rows[offset + i] = values
        elif "src" in item:
            for i in range(count):
                rows[offset + i] = None
        offset += count
    return rows


def get_function(session, anchors, entry, diagnostics):
    rendered = []
    raw = []
    text = []
    all_claims = []
    source_pages = []
    mapped = defaultdict(list)
    error_seen = False
    start = 0
    while True:
        page = session.query(entry, 4096, start)
        if page.get("error"):
            error_seen = True
            diagnostics["page_errors"] += 1
            break
        lines = body(page)
        text.extend(lines)
        candidates = {}
        row_addresses = {}
        sources = source_rows(page) if getattr(session, "source_map", False) else {}
        for i, line in enumerate(lines):
            forms = row_calls(line, anchors.export_names)
            if not forms:
                continue
            machine, complete, named, _ = forms
            if i in sources and len(machine) + len(complete) == 1:
                term, = machine or complete
                pc = anchors.source_call(entry, sources[i], term[0])
                if pc is not None:
                    mapped[pc].append((term, named))
                else:
                    diagnostics["unverified_source_call"] += 1
                continue
            candidates[i] = forms
        # Multi-line responses use a single source address for the page. Query
        # the line and its neighboring source rows using the public pagination.
        for i in sorted({j for i in candidates for j in (i, i + 1) if j < len(lines)}):
            single = session.query(entry, 1, start + i)
            items = single.get("lines", [])
            if len(items) != 1 or not same_row(items[0]["text"], lines[i]):
                diagnostics["page_row_disagreement"] += 1
                continue
            row_addresses[i] = items[0]["rva"]
        for i, forms in candidates.items():
            anchor = row_addresses.get(i)
            if not isinstance(anchor, int):
                diagnostics["unmapped_no_display_anchor"] += 1
                continue
            next_rva = row_addresses.get(i + 1)
            all_claims.append((anchor, next_rva, lines[i], forms))
        source_pages.append((start, lines, row_addresses))
        if not page.get("limited"):
            break
        next_skip = page.get("next_skip", start + len(lines))
        if not lines or next_skip <= start or next_skip > 100_000:
            diagnostics["unread_page"] += 1
            error_seen = True
            break
        diagnostics["continued_pages"] += 1
        start = next_skip

    displayed = sorted({a for anchor, next_rva, _, _ in all_claims
                        for a in (anchor, next_rva) if isinstance(a, int)})
    legacy_displayed = sorted({a for anchor, next_rva, _, (machine, complete, named, _) in all_claims
                               if named < len(machine) + len(complete)
                               for a in (anchor, next_rva) if isinstance(a, int)})
    fully_paged = None
    reliable = not error_seen

    def display_boundaries():
        nonlocal fully_paged, reliable
        if fully_paged is None:
            fully_paged = set()
            for start, lines, row_addresses in source_pages:
                for i, source in enumerate(lines):
                    if i not in row_addresses:
                        items = session.query(entry, 1, start + i).get("lines", [])
                        if len(items) == 1 and same_row(items[0]["text"], source):
                            row_addresses[i] = items[0]["rva"]
                    if isinstance(row_addresses.get(i), int):
                        fully_paged.add(row_addresses[i])
                    else:
                        reliable = False
        return fully_paged

    for anchor, next_row, line, (machine, complete, named, terms) in all_claims:
        if len(machine) + len(complete) > 1:
            calls = anchors.folded_calls(anchor, entry, display_boundaries(), len(terms)) if terms else None
            if not reliable or not calls or any(call_target(anchors.pe, pc) != term[0]
                                                for pc, term in zip(calls, terms)):
                diagnostics["unverified_multiple_calls"] += 1
                diagnostics["unmapped_machine_call"] += len(machine)
                diagnostics["unmapped_complete_call"] += len(complete)
                continue
            diagnostics["ordered_conditional_calls"] += len(calls)
            if named:
                diagnostics["named_export_attribution"] += named
            for pc, term in zip(calls, terms):
                (raw if len(term) == 2 else rendered).append((pc, *term))
            continue
        boundaries = displayed if named else legacy_displayed
        index = bisect_right(boundaries, anchor)
        next_source = boundaries[index] if index < len(boundaries) else anchors.end
        if named:
            call = anchors.unique_linear_call(anchor, min(next_row or anchors.end, next_source), entry)
        else:
            call = anchors.call(anchor, next_source)
        targets = {item[0] for item in complete} if complete else {item[0] for item in machine}
        if call is None and len(targets) == 1 and re.match(r"\s*(?:L[0-9a-f]+:\s*)?if\b", line):
            candidates = anchors.folded_calls(anchor, entry, display_boundaries(), follow_call=named)
            if candidates and call_target(anchors.pe, candidates[0]) in targets:
                call = candidates[0]
                key = "folded_conditional_call" if complete else "folded_conditional_raw"
                diagnostics[key] += 1
        if named and (call is None or call_target(anchors.pe, call) not in targets):
            diagnostics["unverified_named_export_attribution"] += 1
            continue
        if named:
            diagnostics["named_export_attribution"] += 1
        if call is None:
            diagnostics["unmapped_machine_call"] += len(machine)
            diagnostics["unmapped_complete_call"] += len(complete)
            continue
        if call != anchor:
            diagnostics["folded_complete_call"] += len(complete)
        raw.extend((call, target, kind) for target, kind in machine)
        rendered.extend((call, target, count, expr) for target, count, expr in complete)
    # The optional source map may supply one physical site per row.
    # Repeated claims are ambiguous. Do not choose the most complete
    # expression or consult expected arguments to disambiguate.
    if mapped:
        other = {row[0] for row in rendered + raw}
        if mapped.keys() & other:
            rendered = [row for row in rendered if row[0] not in mapped]
            raw = [row for row in raw if row[0] not in mapped]
        for pc, claims in mapped.items():
            if len(claims) != 1 or pc in other:
                diagnostics["overlapping_source_calls"] += 1
                continue
            (term, named), = claims
            diagnostics["source_calls"] += 1
            diagnostics["named_export_attribution"] += named
            (raw if len(term) == 2 else rendered).append((pc, *term))
    # Keep a usable first page even if a later attempt could not be read.
    state = "failed" if error_seen and not text else "ok"
    return [entry, state, raw, "\n".join(text), rendered]


def export(executable, binary, entries, output, unique_export_names=False, compact=False, source_map=False):
    anchors = CallAnchors(binary, unique_names=unique_export_names)
    diagnostics = Counter()
    temporary = output.with_suffix(output.suffix + ".tmp")
    with output.with_suffix(".stderr.log").open("wb") as error_log:
        session = Session(executable, binary, error_log, compact, source_map)
        try:
            with temporary.open("w", encoding="utf-8") as result:
                for entry in entries:
                    print(json.dumps(get_function(session, anchors, entry, diagnostics),
                                     ensure_ascii=False), file=result)
        finally:
            session.close()
    temporary.replace(output)
    output.with_suffix(".summary.json").write_text(json.dumps(diagnostics), encoding="utf-8")
    print(binary.stem, json.dumps(diagnostics), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("binary", type=Path)
    cli.add_argument("entries", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--unique-export-names", action="store_true",
                     help="Attribute exact public PE export names to their independently decoded E8 targets")
    cli.add_argument("--session", choices=("full", "compact"), default="full", help="Session row format for scoring")
    cli.add_argument("--source-map", action="store_true",
                     help="Verify single calls from mapped instruction RVAs, independently of display order")
    args = cli.parse_args()
    export(args.executable.resolve(strict=True), args.binary.resolve(strict=True),
           json.loads(args.entries.read_text(encoding="utf-8")), args.output, args.unique_export_names,
           args.session == "compact", args.source_map)


if __name__ == "__main__":
    main()
