"""Export Hex-Rays ctree calls together with the final pseudocode."""

import json
from pathlib import Path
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


def export(output, entries, compiler):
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
                    visitor = Calls(result, base)
                    visitor.apply_to(result.body, None)
                    row = [entry, "ok", visitor.calls, text, visitor.rendered]
            except Exception:
                row = [entry, "exception", [], traceback.format_exc(), []]
        print(json.dumps(row, ensure_ascii=False), file=output)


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
            export(output, entries, compiler)
        except Exception:
            print(json.dumps([-1, "fatal", [], traceback.format_exc(), []]), file=output)
            status = 1
    temporary.replace(path)
    return status


ida_pro.qexit(main())
