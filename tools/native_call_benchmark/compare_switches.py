"""Lock discovery and each indexed arm across two DFA builds or page sizes.

Supply a JSON array of paths to the same binaries for both captures. This is
a preservation check. It does not prove that either build recovered every edge.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Timer
import argparse
import hashlib
import json
import os
import subprocess
import tempfile


def fingerprint(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def pages(p, query):
    command, seen, lines, coverage = query, set(), [], []
    while True:
        p.stdin.write((command + "\n").encode())
        p.stdin.flush()
        page = json.loads(p.stdout.readline())
        if "error" in page:
            raise ValueError((query, command, page["error"]))
        status = page["coverage"]
        if not coverage or status != coverage[-1]:
            coverage.append(status)
        lines.extend((int(line["at"], 16), line["text"]) for line in page["lines"])
        if not page["limited"]:
            return lines, coverage, len(seen) + 1
        token = json.dumps(page["next"], sort_keys=True)
        # A scan may hit the work budget before finding the next site.
        if page["next"] is None or token in seen:
            raise ValueError((query, "stalled", token))
        seen.add(token)
        command = "next"


def capture(exe, image, limit, cache, timeout):
    cmd = [exe, image, "--session-compact", "--json-v2", "--gpu=off", "--json-errors"]
    with subprocess.Popen(cmd, env=dict(os.environ, DFA_CACHE=cache),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        timer = Timer(timeout, p.kill)
        timer.start()
        try:
            table, coverage, count = pages(p, f"switches * {limit}")
            sites = {}
            for addr, description in table:
                key = hex(addr)
                if key in sites:
                    raise ValueError(("duplicate switch", key))
                slots, status, n = pages(p, f"explain {key}[*] {limit}")
                sites[key] = dict(description=description, slots=slots, coverage=status)
                count += n
            p.stdin.close()
            if p.wait() or p.stdout.read(1):
                raise ValueError(("exit or unexpected page", p.returncode))
        except Exception as error:
            p.kill()
            raise ValueError((exe, image, limit, str(error))) from error
        finally:
            timer.cancel()
    return dict(sites=sites, coverage=coverage, pages=count)


def compare(args, image):
    with tempfile.TemporaryDirectory(dir=args.out) as cache:
        before = capture(args.before, image, args.reference_limit, cache, args.timeout)
    with tempfile.TemporaryDirectory(dir=args.out) as cache:
        after = capture(args.after, image, args.limit, cache, args.timeout)
    a, b = before["sites"], after["sites"]
    changed = {ip: (a.get(ip), b.get(ip)) for ip in sorted(a.keys() | b.keys())
               if a.get(ip) != b.get(ip)}
    def counts(result):
        return [len(result["sites"]), sum(len(t["slots"]) for t in result["sites"].values()),
                result["pages"]]
    return dict(path=str(image), sha256=fingerprint(image), before=counts(before), after=counts(after),
                coverage=[before["coverage"], after["coverage"]], changed=changed)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("before", "after", "images", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--timeout", type=int, default=180)
    p.add_argument("--reference-limit", type=int, default=255)
    p.add_argument("--limit", type=int, default=255)
    args = p.parse_args()
    images = [Path(f).resolve(strict=True) for f in json.loads(args.images.read_bytes())]
    if not images or len(set(images)) != len(images):
        p.error("expected a nonempty list of distinct binaries")
    args.out.mkdir(exist_ok=True, parents=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda img: compare(args, img), images))
    report = dict(before=fingerprint(args.before), after=fingerprint(args.after),
                  limits=[args.reference_limit, args.limit], images=results)
    (args.out / "switches.json").write_text(json.dumps(report, indent=1), encoding="utf-8")
    for side in ("before", "after"):
        print(side, "images", len(results), "sites/slots/pages",
              *map(sum, zip(*(r[side] for r in results))))
    changes = sum(len(r["changed"]) for r in results)
    # The first partial can occur on different pages. The final coverage
    # must agree, and a continuation may never clear a previous partial.
    coverage = sum(a[-1] != b[-1] for a, b in (r["coverage"] for r in results))
    cleared = sum(any(a["status"] == "partial" and b["status"] != "partial"
                      for a, b in zip(seq, seq[1:])) for r in results for seq in r["coverage"])
    print("changed sites", changes, "changed discovery coverage", coverage, "cleared partial", cleared)
    if changes or coverage or cleared:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
