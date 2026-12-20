"""Use the public compact session for the same queries as the reference exporters."""

from collections import Counter
import json
import os
import re
import subprocess
import time

from export_dfa_calls import CallAnchors, Session, get_function
from run_modules import load, save, section
from run_reference import check_records
from switch_reference import tables


class BenchSession(Session):
    scope = None

    def ask(self, command):
        self.process.stdin.write((command + "\n").encode("ascii"))
        self.process.stdin.flush()
        reply = self.process.stdout.readline()
        if not reply:
            raise RuntimeError(f"DFA closed during {command}")
        page = json.loads(reply)
        if page.get("scope_ref") == "prev":
            page["scope"] = self.scope
        self.scope = page.get("scope")
        return page

    def query(self, entry, limit, skip):
        start = time.perf_counter_ns()
        page = self.ask(f"explain rva:{entry:x} {limit} {skip}")
        # The existing call scorer can ask for extra coordinates to map
        # text to physical instructions. They are not body reads.
        if limit == 4096:
            self.ns += time.perf_counter_ns() - start
            if not skip:
                self.first_scope = self.scope or ""
            if page.get("lines") and not page.get("limited"):
                self.ready_ms = time.time_ns() // 1_000_000
        return page

    def pages(self, command, errors, *, search=False):
        for _ in range(10000):
            reply = self.ask(command)
            if reply.get("error"):
                errors[command.split()[0]] += 1
                return
            yield from reply.get("hits" if search else "lines", ())
            if not reply.get("limited"):
                return
            command = "search-next" if search else "next"
        raise RuntimeError(f"Unfinished page sequence: {command}")


def collect(session, out, name, entries, anchors, plan):
    times, assembly, calls, jumps, reverse, hits = [], [], [], [], [], []
    errors, diagnostics = Counter(), Counter()
    metrics = dict(read_ns=times, asm=assembly, calls=calls, jumps=jumps, xref=reverse,
                   search=hits, errors=errors, diagnostics=diagnostics)
    with (out / (name + ".dfa.jsonl")).open("w", encoding="utf-8") as stream:
        for entry in entries:
            session.ns, session.first_scope, session.ready_ms = 0, "", None
            row = get_function(session, anchors, entry, diagnostics)
            if row[1] == "ok" and row[3].strip() and session.ready_ms is not None:
                times.append([entry, session.ns])
                metrics.setdefault("first_ms", session.ready_ms)
                if session.first_scope.startswith("assembly"):
                    metrics.setdefault("assembly_only", []).append(entry)
            print(json.dumps(row, ensure_ascii=False), file=stream)

    for pc in plan["asm"]:
        # A single asm query intentionally stops on a branch. The next
        # address of a linear sweep gives its length even at a return.
        block = anchors.pe.get_section_by_rva(pc)
        end = min(pc + 16, block.VirtualAddress + min(block.Misc_VirtualSize, block.SizeOfRawData))
        page = session.ask(f"linear-asm rva:{pc:x}..{end:x} 1")
        lines = page.get("lines")
        if lines and lines[0]["rva"] == pc:
            following = page.get("next_address", "").split("..")[0]
            if following.startswith("0x"):
                assembly.append([pc, int(following, 16) - pc])
        elif page.get("error"):
            errors["asm"] += 1
    for entry in entries:
        for row in session.pages(f"calls direct:rva:{entry:x} 4096", errors):
            match = re.match(r"\+0x([\da-fA-F]+)\b", row["text"])
            if match:
                calls.append([entry, row["rva"], int(match[1], 16)])
            else:
                errors["unparsed_call"] += 1
        for row in session.pages(f"function-asm rva:{entry:x} 4096", errors):
            match = re.match(r"(?:j\w+|loop\w*)\s+\+0x([\da-fA-F]+)\b", row["text"])
            if match:
                jumps.append([entry, row["rva"], int(match[1], 16)])
    for target in entries:
        for row in session.pages(f"xref call:rva:{target:x} 4096", errors):
            reverse.append([row["rva"], target])
    _, offset, size = section(anchors.pe)
    for i, word in enumerate(plan["words"]):
        for hit in session.pages(f"search-in .rdata {word}", errors, search=True):
            width = 2 if hit["encoding"] == "utf16le" else 1
            pos = hit["offset"] - offset
            if 0 <= pos <= size - width * len(word):
                hits.append([i, width - 1, pos])
    # The other exporters already record all outgoing jump edges. In DFA
    # the compact slot list is separate from the function assembly.
    metrics["switches"] = {}
    for pc in tables(anchors.pe, anchors.ranges):
        page = session.ask(f"explain rva:{pc:x}[*] 4096")
        if page.get("limited"):
            raise ValueError(f"Truncated table at {pc:x}")
        rows = [row["rva"] for row in page.get("lines", [])
                if re.match(r"^\[\d+\]", row["text"])]
        metrics["switches"][str(pc)] = [session.scope, rows]
    return metrics


def run_dfa(executable, out, images, *, modules):
    binary, = images
    name = binary.stem
    entries = load(out / (name + ".entries"))
    plan = load(out / (name + ".probes.json"))
    anchors = CallAnchors(binary, unique_names=True)
    old = os.environ.get("DFA_CACHE")
    os.environ["DFA_CACHE"] = str(out / "cache")
    try:
        with (out / (name + ".stderr.log")).open("wb") as log:
            session = BenchSession(executable, binary, log, compact=True)
            try:
                metrics = collect(session, out, name, entries, anchors, plan)
            finally:
                session.close()
    finally:
        if old is None:
            del os.environ["DFA_CACHE"]
        else:
            os.environ["DFA_CACHE"] = old
    metrics["version"] = subprocess.check_output([executable, "--version"], text=True).strip()
    save(out / (name + ".dfa.metrics.json"), metrics)
    check_records(out, name, "dfa")
