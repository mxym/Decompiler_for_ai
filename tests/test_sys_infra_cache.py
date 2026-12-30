"""Cache publication under contention, cancellation and full-file identity."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import mmap
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

from test_native_query import image, program


@contextmanager
def locked(path, offset=0, width=1):
    # Match DFA's OS locks. A lock owner remains alive until the test releases
    # it, so a worker that waits without a stop check cannot pass by accident.
    with path.open("a+b") as handle:
        if os.name == "nt":
            import msvcrt
            handle.seek(offset)
            msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, width)
        else:
            import fcntl
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def files(root):
    return {p.name: p.stat().st_mtime_ns for p in root.rglob("*.qix")}


def builder_lock(index):
    if os.name == "nt":
        return locked(index.with_name("builders.lock"), int(index.stem[:15], 16))
    return locked(index.with_suffix(".build"))


def xref(exe, path, cache):
    raw = subprocess.check_output([exe, path, "--xref=call:1020", "--json=v1", "--gpu=off"],
                                  env=dict(os.environ, DFA_CACHE=str(cache)), timeout=30)
    return json.loads(raw)["lines"]


def check(exe, root, reader):
    cache = root / "cache"
    folder = cache / "dfa-xrefs-v1"
    folder.mkdir(parents=True)
    writer = folder / "writer.lock"
    env = dict(os.environ, DFA_CACHE=str(cache))
    sample = root / "0.exe"
    paths = []
    for i in range(8):
        path = root / f"{i}.exe"
        path.write_bytes(image())
        paths.append(path)
    baseline = [{"rva": 0x1000, "text": "call"}]

    def session(path):
        return subprocess.Popen([exe, path, "--json=v1", "--session", "--gpu=off"],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)

    def send(proc, row):
        proc.stdin.write(row + b"\n")
        proc.stdin.flush()

    def read(proc):
        return json.loads(reader.submit(proc.stdout.readline).result(timeout=5))

    # All eight publishers miss at once. None may silently drop its distinct
    # index just because a different process is publishing in that directory.
    workers = []
    try:
        for path in paths:
            p = session(path)
            workers.append(p)
            send(p, b"asm entry 1")
            assert read(p)["lines"][0]["rva"] == 0x1000
        # A Windows batch publisher holds byte one along with byte zero.
        # Simulate a slow batch beyond the ordinary foreign-lock timeout.
        with locked(writer, width=2):
            for p in workers:
                send(p, b"xref call:0x1020")
            time.sleep(0.7 if os.name == "nt" else 0.05)
            assert not files(cache)
        for p in workers:
            out, err = p.communicate(timeout=20)
            assert p.returncode == 0 and not err and json.loads(out)["lines"] == baseline, (out, err)
    finally:
        for p in workers:
            if p.poll() is None:
                p.kill()
                p.communicate()
    before = files(cache)
    assert len(before) == len(workers) and not list(cache.rglob("*.tmp"))
    for path in paths:
        assert xref(exe, path, cache) == baseline
    assert files(cache) == before

    # The same target in a new cache has the same key. Force a miss and hold
    # the builder lock. EOF and explicit cancel both have to stop the wait.
    own = root / "cancel"
    assert xref(exe, sample, own) == baseline
    index, = own.rglob("*.qix")
    index.unlink()
    env["DFA_CACHE"] = str(own)
    for explicit in (True, False):
        with session(sample) as p:
            try:
                with builder_lock(index):
                    send(p, b"xref 0x1020&")
                    assert read(p) == {"pending": "xref"}
                    time.sleep(0.03)
                    send(p, b"status")
                    assert read(p) == {"xref": "running"}
                    if explicit:
                        send(p, b"cancel")
                        send(p, b"asm entry 1")
                    out, err = p.communicate(timeout=4)
                    assert not p.returncode and not err
                    if explicit:
                        cancel, good = map(json.loads, out.splitlines())
                        assert cancel == {"cancelled": "xref"} and good["lines"][0]["rva"] == 0x1000
                    else:
                        assert not out
                    assert not files(own) and not list(own.rglob("*.tmp"))
            finally:
                if p.poll() is None:
                    p.kill()
                    p.communicate()
    # A cancelled open must not look like an initialized, empty mapping.
    # Reuse each session and force all eight to wait on the same key.
    workers.clear()
    try:
        with builder_lock(index):
            for _ in range(8):
                p = session(sample)
                workers.append(p)
                send(p, b"xref call:0x1020&")
                assert read(p) == {"pending": "xref"}
            time.sleep(0.03)
            for p in workers:
                send(p, b"cancel\nxref call:0x1020&")
                assert read(p) == {"cancelled": "xref"}
                assert read(p) == {"pending": "xref"}
            time.sleep(0.03)
            for p in workers:
                send(p, b"status")
                assert read(p) == {"xref": "running"}
                send(p, b"wait")
            assert not files(own)
        first = None
        for p in workers:
            out, err = p.communicate(timeout=20)
            assert p.returncode == 0 and not err and json.loads(out)["lines"] == baseline, (out, err)
            stat = index.stat()
            identity = (stat.st_ino, stat.st_mtime_ns)
            if first is None:
                first = identity
            assert identity == first
        assert list(own.rglob("*.qix")) == [index] and not list(own.rglob("*.tmp"))
    finally:
        for p in workers:
            if p.poll() is None:
                p.kill()
                p.wait()
    assert xref(exe, sample, own) == baseline
    stamp = sample.stat().st_mtime_ns
    with sample.open("r+b") as stream:
        stream.seek(0x201)
        stream.write(b"\x2b")
    os.utime(sample, ns=(stamp, stamp))
    assert not xref(exe, sample, own)
    assert len(files(own)) == 2


def pending_session(exe, root, reader):
    # The jump at 1000 reaches a call that the main entry at 1010 cannot
    # reach. The incoming edge must come from the image-wide index.
    sample = root / "split.exe"
    data, entries = program([bytes.fromhex(h) for h in [
        "e9 0f000000", "c3 cc cc cc b9 2a000000 85 d2 74 05 e8 0e000000 83 c0 01 c3", "8b c1 c3"]])
    raw = len(data) - 12*len(entries)
    rva, size = struct.unpack_from("<II", data, 0x98+136)
    for i in range(len(entries)):
        struct.pack_into("<I", data, raw+12*i+8, rva+size)
    struct.pack_into("<III", data, 0x98+240+48, size+4, rva, size+4)
    sample.write_bytes(data + b"\x01\0\0\0")
    cache = root / "pending"
    env = dict(os.environ, DFA_CACHE=str(cache))
    command = [exe, sample, "--session=full", "--gpu=off"]
    find = "xref call:0x1030"
    local = ["explain call:0x101d 1", "origin 0x101d,rcx", "guards 0x101d"]
    callers = ["explain caller:0x1030,1 1", "origin caller:0x1030,1,rcx", "guards caller:0x1030,1"]
    commands = [find, *local, *callers]
    reference = subprocess.check_output([*command, "--json=v2"], env=env, timeout=10,
                                        input=("\n".join(commands)+"\n").encode())
    expected = list(map(json.loads, reference.splitlines()))
    assert [r["lines"][0]["at"] for r in expected] == ["0x101d"] + ["0x1019", "0x1014", "0x101b"]*2
    index, = cache.rglob("*.qix")

    for version, finish in (("--json=v2", "eof"), ("--json=v2", "wait"), ("--json=v1", "wait")):
        index.unlink(missing_ok=True)
        with subprocess.Popen([*command, version], env=env, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
            def send(row):
                p.stdin.write((row+"\n").encode())
                p.stdin.flush()

            def ask(row):
                send(row)
                return json.loads(reader.submit(p.stdout.readline).result(timeout=5))

            try:
                with builder_lock(index):
                    if version == "--json=v2":
                        assert ask("functions * 1")["first_handle"] == "@sym:1"
                    assert ask(find+"&")["pending"] == "xref"
                    if version == "--json=v2":
                        for cmd in commands:
                            err = ask(cmd)["error"]
                            assert err["retryable"] and "pending" in err["message"], (cmd, err)
                        assert ask("next")["first_handle"] == "@sym:2"
                        assert ask("asm @1 1")["lines"][0]["at"] == "0x1010"
                        assert ask("explain entry 1")["lines"][0]["at"] == "0x1000"
                        assert not ask("origin caller:0x1030,1,bad")["error"]["retryable"]
                        assert ask("status")["xref"] == "running"
                        if finish == "eof":
                            assert p.communicate(timeout=4) == (b"", b"")
                            assert not p.returncode and not files(cache)
                            continue
                    else:
                        # V1 still waits for the builder on a synchronous query.
                        send(find)
                        ready = reader.submit(p.stdout.readline)
                        time.sleep(0.05)
                        assert not ready.done()
                if version == "--json=v2":
                    assert ask("wait") == expected[0]
                    assert ask("asm @sym:1 1")["lines"][0]["at"] == "0x1000"
                    assert ask("asm @ref:1 1")["lines"][0]["at"] == "0x101d"
                    for cmd, want in zip(commands, expected):
                        got = ask(cmd)
                        assert got["lines"] == want["lines"] and got.get("call") == want.get("call"), (cmd, got)
                        assert "pending" not in got["scope"]
                else:
                    assert json.loads(ready.result(timeout=5)) == ask("wait")
                    assert ask(callers[1])["lines"][0]["rva"] == 0x1014
                assert p.communicate(timeout=4) == (b"", b"") and not p.returncode
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()


def mapped_update(exe, root):
    # A writable Windows mapping can expose new data even after it closes,
    # well before the file's USN and change time catch up with the writes.
    sample = root / "mapped.exe"
    cache = root / "mapped-cache"
    env = dict(os.environ, DFA_CACHE=str(cache))
    with sample.open("wb") as stream:
        stream.write(image())
        stream.truncate(9 << 20)
    word = b"mapped-late-record"
    pos = sample.stat().st_size - len(word)

    def search(build=False):
        result = subprocess.run([exe, sample, "--search="+word.decode(), "--gpu=off", "--json=v1",
                                 *(["--search-index"] if build else [])], env=env, capture_output=True, timeout=20)
        assert not result.stderr and result.returncode in (0, 1)
        return [json.loads(row)["offset"] for row in result.stdout.splitlines()]

    assert xref(exe, sample, cache) and not search(True)
    before = files(cache)
    assert len(before) == 2
    with sample.open("r+b") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_WRITE) as view:
        view[0x201] = 0x2b
        view[pos:] = word
        assert not xref(exe, sample, cache) and search(True) == [pos]
        assert files(cache) == before
    assert not xref(exe, sample, cache) and search() == [pos]
    assert search(True) == [pos] and search() == [pos]


def disjoint_regions(exe, root):
    data = image()
    path = root / "disjoint.exe"
    cache = root / "disjoint-cache"
    late = (8 << 20) + 512
    first = 0x98+240
    struct.pack_into("<I", data, first+20, late)
    # Place the section containing the actual call after a physical gap,
    # in reverse raw order. Leave the original bytes in the gap.
    with path.open("wb") as stream:
        stream.write(data)
        stream.seek(late)
        stream.write(data[0x200:0x400])
        stream.truncate(12 << 20)
    assert xref(exe, path, cache) == [{"rva": 0x1000, "text": "call"}]
    stamp = path.stat().st_mtime_ns

    def change(at, new):
        with path.open("r+b") as stream:
            stream.seek(at)
            stream.write(new)
        os.utime(path, ns=(stamp, stamp))

    change(late+1, b"\x2b")
    assert not xref(exe, path, cache)
    change(first+20, struct.pack("<I", 0x200))
    assert xref(exe, path, cache) == [{"rva": 0x1000, "text": "call"}]
    # Changing only a header field must also update reachability.
    change(0x98+16, struct.pack("<I", 0x1020))
    assert not xref(exe, path, cache)


def large_file(exe, root):
    # Optional integration probe on a second volume, e.g. Windows exFAT.
    path = root / "over-budget-input.exe"
    cache = root / "cache"
    # Place a real section past 256 MiB. Both its contents and the code
    # must invalidate xrefs. A trailing search-only overlay is independent.
    data = image()
    late = 258 << 20
    struct.pack_into("<I", data, 0x98+240+40+20, late)
    with path.open("wb") as stream:
        stream.write(data)
        stream.seek(late)
        stream.write(data[0x400:0x600])
        stream.truncate((260 << 20) + 71)
    expected = xref(exe, path, cache)
    assert expected == [{"rva": 0x1000, "text": "call"}]
    original = files(cache)
    assert len(original) == 1 and xref(exe, path, cache) == expected and files(cache) == original
    stamp = path.stat().st_mtime_ns
    for pos, value, count in [((258 << 20) + 19, 73, 2), (0x201, 0x2b, 3)]:
        with path.open("r+b") as stream:
            stream.seek(pos)
            stream.write(bytes([value]))
        os.utime(path, ns=(stamp, stamp))
        assert xref(exe, path, cache) == (expected if count == 2 else [])
        assert len(files(cache)) == count

    # A search mask is especially sensitive to stale data. Deliberately
    # insert the first occurrence into a previously rejected late block.
    cache = root / "search-cache"
    env = dict(os.environ, DFA_CACHE=str(cache))
    command = [exe, path, "--search=late-hit-98765", "--json=v1", "--gpu=off"]
    def search(build):
        proc = subprocess.run([*command, *(["--search-index"] if build else [])],
                              env=env, capture_output=True, timeout=30)
        assert proc.returncode in (0, 1) and not proc.stderr, proc
        return [json.loads(row)["offset"] for row in proc.stdout.splitlines()]

    assert not search(True)
    initial = files(cache)
    assert len(initial) == 1 and not search(False) and files(cache) == initial
    pos = (259 << 20) - 2
    with path.open("r+b") as stream:
        stream.seek(pos)
        stream.write(b"late-hit-98765")
    os.utime(path, ns=(stamp, stamp))
    assert search(False) == [pos] and search(True) == [pos] and search(False) == [pos]


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(max_workers=1) as reader:
        check(binary, Path(directory), reader)
        disjoint_regions(binary, Path(directory))
        pending_session(binary, Path(directory), reader)
        if os.name == "nt":
            mapped_update(binary, Path(directory))
    if os.environ.get("DFA_TEST_SECOND_VOLUME"):
        with tempfile.TemporaryDirectory(dir=os.environ["DFA_TEST_SECOND_VOLUME"]) as directory:
            large_file(binary, Path(directory))
    print("PASS concurrent publication, process-lock cancellation and file identity")
