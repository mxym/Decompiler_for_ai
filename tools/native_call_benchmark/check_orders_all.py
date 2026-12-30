"""Check every mapped call and executable entry with five independent session orders."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
import argparse
import hashlib
import json
import os
import random
import subprocess
import tempfile
import time

import pefile


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def dump(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()


def subjects(config, name):
    ids = {}
    for site, caller, *_ in load(config.mapped / 'more/capture' / (name + '.stats.json'))[0]:
        ids[site, caller] = True
    entries = load(config.entries / 'cap/dfa' / name / (name + '.entries'))
    with pefile.PE(str(config.source / (name + '.dll')), fast_load=True) as image:
        code = [entry for entry in entries if (section := image.get_section_by_rva(entry))
                and section.Characteristics & 0x20000000]
    if not code or len(set(code)) != len(code):
        raise ValueError(f'Empty or duplicate entries for {name}')
    calls = sorted(set(site for site, _ in ids))
    return ([f'explain call:0x{ip:x}' for ip in calls]
            + [f'origin 0x{ip:x},rcx 128 0 0x{caller:x}' for ip, caller in sorted(ids)]
            + [f'explain 0x{ip:x} 4096' for ip in code]), [len(calls), len(ids), len(code)]


def query(config, name, commands, order, part):
    env = dict(os.environ, DFA_CACHE=str(config.out / ('cache-' + name)))
    image = config.source / (name + '.dll')
    with tempfile.TemporaryFile(dir=config.out) as inv, tempfile.TemporaryFile(dir=config.out) as capture:
        for i in order:
            inv.write(commands[i].encode() + b'\n')
        inv.seek(0)
        proc = subprocess.run([config.exe, image, '--session', '--json=v1', '--gpu=off'],
                              stdin=inv, stdout=capture, stderr=subprocess.PIPE,
                              env=env, timeout=7200)
        if proc.returncode or proc.stderr:
            (config.out / (name + f'-{part}.stderr')).write_bytes(proc.stderr)
        if proc.returncode or proc.stderr:
            raise RuntimeError((name, part, proc.returncode, proc.stderr[:300]))
        capture.seek(0)
        scope = None
        for i, line in zip(order, capture, strict=True):
            obj = json.loads(line)
            if 'scope' in obj:
                scope = obj['scope']
            if 'scope_ref' in obj:
                if obj['scope_ref'] != 'prev' or scope is None:
                    raise ValueError((name, part, 'invalid scope reference', i))
                obj['scope'] = scope
                del obj['scope_ref']
            semantics = dump(obj)
            obj.pop('scope', None)
            yield i, sha(line), sha(semantics), sha(dump(obj)), obj.get('error'), semantics


def run_one(config, name):
    t = time.monotonic()
    dest = config.out / name
    cmds, counts = subjects(config, name)
    index = list(range(len(cmds)))
    if not cmds or len(set(cmds)) != len(cmds):
        raise ValueError(f'Empty or duplicate commands for {name}')
    default = {}
    offsets = []
    stats = Counter()
    err = []
    with tempfile.TemporaryFile(dir=config.out) as baseline, dest.with_name(name + '.diff.jsonl').open('wb') as mismatch:
        for part in range(5):
            order = index.copy()
            if part == 1:
                order.reverse()
            if part >= 2:
                random.Random(part-1).shuffle(order)
            for i, raw, sem, lines, error, full in query(config, name, cmds, order, part):
                stats['outputs'] += 1
                if error:
                    stats['errors'] += 1
                if not part:
                    if error:
                        err.append([cmds[i], error])
                    offsets.append(baseline.tell())
                    baseline.write(full + b'\n')
                    default[i] = (raw, sem, lines)
                    continue
                a, b, c = default[i]
                stats['raw'] += a != raw
                stats['sem'] += b != sem
                stats['lines'] += c != lines
                if b != sem or c != lines:
                    baseline.seek(offsets[i])
                    mismatch.write(dump([part, cmds[i], json.loads(baseline.readline()), json.loads(full)]) + b'\n')
    if stats['outputs'] != 5 * len(cmds):
        raise ValueError(f'Incomplete replies for {name}')
    output = dict(name=name, commands=len(cmds), counts=counts, stats=stats, failures=err,
                  seconds=round(time.monotonic() - t, 3), normalized=sha(dump([(cmds[i],v[1]) for i, v in default.items()])))
    dest.with_name(name + '.json').write_bytes(dump(output))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ('exe', 'source', 'mapped', 'entries', 'out'):
        parser.add_argument('--' + option, type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=5)
    args = parser.parse_args()
    names = [x['name'] for x in load(args.source / 'manifest.json')]
    if not names or len(names) != len(set(names)):
        parser.error("expected a non-empty manifest with unique sample names")
    args.out.mkdir(exist_ok=True, parents=True)
    exe = sha(args.exe.read_bytes())
    total = Counter()
    summaries = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for job in as_completed([pool.submit(run_one, args, name) for name in
                                 sorted(names, key=lambda n: -(args.mapped / 'more/capture' / (n + '.stats.json')).stat().st_size)]):
            result = job.result()
            summaries.append(result)
            total.update(result['stats'])
            print(result['name'], result['counts'], result['stats'], result['seconds'], flush=True)
    if sha(args.exe.read_bytes()) != exe or len(summaries) != len(names):
        raise ValueError('Executable changed or incomplete results')
    totals = [sum(r['counts'][i] for r in summaries) for i in range(3)]
    print(totals, total, flush=True)
    (args.out / 'results.json').write_bytes(dump(dict(sha256=exe, totals=totals, stats=total,
                                                       samples=sorted(summaries, key=lambda r: r['name']))))
    if total['sem'] or total['lines']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
