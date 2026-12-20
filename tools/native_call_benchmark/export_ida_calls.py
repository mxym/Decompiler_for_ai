"""Export Hex-Rays ctree calls together with the final pseudocode."""

import json
from pathlib import Path
import time
import traceback

import ida_auto
import ida_funcs
import ida_hexrays as hx
import ida_ida
import ida_idaapi
import ida_lines
import ida_nalt
import ida_pro
import ida_typeinf
import idc


class Calls(hx.ctree_visitor_t):
    def __init__(self, function, base):
        super().__init__(hx.CV_FAST)
        self.function = function
        self.base = base
        self.calls = []
        self.rendered = []

    def rva(self, address):
        return None if address == ida_idaapi.BADADDR else address - self.base

    def visit_expr(self, expr):
        if expr.op != hx.cot_call:
            return 0
        callee = expr.x
        while callee.op in (hx.cot_cast, hx.cot_ref, hx.cot_ptr):
            callee = callee.x
        target = self.rva(callee.obj_ea) if callee.op == hx.cot_obj else None
        record = [self.rva(expr.ea), target, len(expr.a)]
        self.calls.append(record)
        self.rendered.append([*record, ida_lines.tag_remove(expr.print1(self.function))])
        return 0


def export(output, entries, compiler, metrics=None):
    if compiler == "ms":
        config = ida_ida.compiler_info_t()
        config.id = ida_typeinf.COMP_MS
        flags = (ida_typeinf.SETCOMP_OVERRIDE | ida_typeinf.SETCOMP_ONLY_ID |
                 ida_typeinf.SETCOMP_BY_USER)
        if not ida_typeinf.set_compiler(config, flags):
            raise RuntimeError("Could not configure Microsoft Win64")
    ida_auto.auto_wait()
    if compiler == "ms" and ida_ida.inf_get_cc_id() != ida_typeinf.COMP_MS:
        raise RuntimeError("PE compiler profile changed during analysis")
    if not hx.init_hexrays_plugin():
        raise RuntimeError("Could not initialize Hex-Rays")
    print(f"Benchmark compiler ID {ida_ida.inf_get_cc_id()}")
    base = ida_nalt.get_imagebase()
    for entry in entries:
        start = time.perf_counter_ns()
        address = base + entry
        function = ida_funcs.get_func(address)
        row = [entry, "unidentified", [], "", []]
        if function is not None and function.start_ea == address:
            try:
                result = hx.decompile(address)
                row[1] = "failed"
                if result:
                    text = "\n".join(ida_lines.tag_remove(line.line)
                                     for line in result.get_pseudocode())
                    if metrics is not None:
                        metrics["read_ns"].append([entry, time.perf_counter_ns() - start])
                        metrics.setdefault("first_ms", time.time_ns() // 1_000_000)
                    visitor = Calls(result, base)
                    visitor.apply_to(result.body, None)
                    row = [entry, "ok", visitor.calls, text, visitor.rendered]
            except Exception:
                row = [entry, "exception", [], traceback.format_exc(), []]
        print(json.dumps(row, ensure_ascii=False), file=output)


def probes(work, stem, entries, metrics):
    import ida_bytes
    import ida_kernwin
    import idautils

    base = ida_nalt.get_imagebase()
    plan = json.loads((work / (stem + ".probes.json")).read_bytes())

    def direct_call(ea):
        return (ida_bytes.get_byte(ea) == 0xe8 and ida_bytes.get_item_size(ea) == 5 and
                idc.print_insn_mnem(ea).lower() == "call")

    metrics["version"] = ida_kernwin.get_kernel_version() + "/" + hx.get_hexrays_version()
    metrics["asm"] = [[pc, ida_bytes.get_item_size(base + pc)] for pc in plan["asm"]
                      if ida_bytes.is_code(ida_bytes.get_flags(base + pc))]
    calls, jumps, refs = [], [], []
    for entry in entries:
        address = base + entry
        refs.extend([src - base, entry] for src in idautils.CodeRefsTo(address, False)
                    if direct_call(src))
        function = ida_funcs.get_func(address)
        if function is None or function.start_ea != address:
            continue
        for pc in idautils.FuncItems(address):
            if not ida_bytes.is_code(ida_bytes.get_flags(pc)):
                continue
            if direct_call(pc):
                rows = calls
            elif idc.print_insn_mnem(pc).lower().startswith(("j", "loop")):
                rows = jumps
            else:
                continue
            rows.extend([entry, pc - base, dest - base] for dest in idautils.CodeRefsFrom(pc, False))
    metrics.update(calls=calls, jumps=jumps, xref=refs)
    start = base + plan["rva"]
    end = start + plan["size"]
    hits = []
    flags = ida_bytes.BIN_SEARCH_FORWARD | ida_bytes.BIN_SEARCH_NOSHOW | ida_bytes.BIN_SEARCH_CASE
    for i, word in enumerate(plan["words"]):
        for enc, encoding in enumerate(("ascii", "utf-16le")):
            value = word.encode(encoding)
            cursor = start
            while cursor + len(value) <= end:
                pos = ida_bytes.find_bytes(value, cursor, range_end=end, flags=flags)
                if pos == ida_idaapi.BADADDR or pos + len(value) > end:
                    break
                hits.append([i, enc, pos - start])
                cursor = pos + 1
    metrics["search"] = hits
    (work / (stem + ".ida.metrics.json")).write_text(json.dumps(metrics), encoding="utf-8")


def main():
    work = Path(idc.ARGV[1])
    input_path = Path(ida_nalt.get_input_file_path())
    entries = json.loads((work / f"{input_path.stem}.entries").read_text(encoding="utf-8"))
    compiler = idc.ARGV[2] if len(idc.ARGV) > 2 else "ms"
    path = work / f"{input_path.stem}.ida.jsonl"
    temporary = path.with_suffix(".tmp")
    status = 0
    with temporary.open("w", encoding="utf-8") as output:
        try:
            metrics = {"read_ns": []} if len(idc.ARGV) > 3 and idc.ARGV[3] == "modules" else None
            export(output, entries, compiler, metrics)
            if metrics is not None:
                probes(work, input_path.stem, entries, metrics)
        except Exception:
            print(json.dumps([-1, "fatal", [], traceback.format_exc(), []]), file=output)
            status = 1
    temporary.replace(path)
    return status


ida_pro.qexit(main())
