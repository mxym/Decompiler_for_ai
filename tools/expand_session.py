"""Expand one DFA --session=refs page at a time to ordinary compact JSON v2."""
import json
import re
import sys


def expand(page):
    if "rows2" not in page and "view2" not in page:
        return page
    view = "view2" in page
    fields = dict(page)
    packed = fields.pop("view2" if view else "rows2")
    modules = fields.pop("dll", [])
    if (not isinstance(packed, list) or "lines" in fields or "rows2" in fields or
            "schema_version" in fields or ("coverage" in fields) == view or not isinstance(modules, list)):
        raise ValueError("inconsistent packed page")
    lines = []
    pc = None
    for row in packed:
        address, space, text = row.partition(" ")
        if not space:
            raise ValueError("missing row separator")
        if re.fullmatch(r"[0-9a-f]{1,8}", address):
            pc = int(address, 16)
        elif pc is not None and re.fullmatch(r"\+[1-9][0-9]{0,2}", address):
            pc += int(address[1:])
            if pc > 0xffffffff:
                raise ValueError("RVA overflow")
        else:
            raise ValueError("invalid packed address")
        name, bang, suffix = text.partition("!")
        if modules and bang and re.fullmatch("[0-9]+", name):
            if int(name) >= len(modules):
                raise ValueError("module index out of range")
            text = modules[int(name)] + bang + suffix
        lines.append({"at": hex(pc), "text": text})
    if view:
        fields["coverage"] = {"status": "view", "unresolved": []}
    fields.setdefault("scope", "")
    fields.setdefault("next", None)
    fields.setdefault("limited", "skip" in (fields["next"] or {}))
    return {"schema_version": "2.0", "lines": lines, **fields}


if __name__ == "__main__":
    for record in sys.stdin.buffer:
        page = expand(json.loads(record))
        sys.stdout.buffer.write((json.dumps(page, ensure_ascii=False, separators=(",", ":"))+"\n").encode())
