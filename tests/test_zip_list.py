"""Check central-directory pagination and its zero-based member identities."""
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch
import warnings
import zipfile


def make_archive(path):
    with zipfile.ZipFile(path, "w") as writer, warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Duplicate name:", category=UserWarning)
        writer.writestr("重复🌱/", b"")
        writer.writestr("重复🌱/same.txt", b"first-hit")
        writer.writestr("重复🌱/same.txt", b"second-hit", zipfile.ZIP_DEFLATED)
        writer.writestr("damaged.txt", b"crc-sentinel")
        writer.writestr("encrypted", b"metadata only")
        writer.writestr("unsupported", b"metadata only")
        for i in range(260):
            writer.writestr(f"page-{i:03d}.txt", b"")
    raw = bytearray(path.read_bytes())
    raw[raw.index(b"crc-sentinel")] ^= 1
    expected = []
    with zipfile.ZipFile(path) as archive:
        central = archive.start_dir
        for index, entry in enumerate(archive.infolist()):
            encrypted = entry.filename == "encrypted"
            method = entry.compress_type
            if encrypted:
                struct.pack_into("<H", raw, central + 8, 1)
                struct.pack_into("<H", raw, entry.header_offset + 6, 1)
            if entry.filename == "unsupported":
                method = 93
                struct.pack_into("<H", raw, central + 10, method)
                struct.pack_into("<H", raw, entry.header_offset + 8, method)
            expected.append(dict(index=index, name=entry.filename, compressed_bytes=entry.compress_size,
                                 uncompressed_bytes=entry.file_size, method=method,
                                 directory=entry.is_dir(), encrypted=encrypted))
            name, extra, comment = struct.unpack_from("<HHH", raw, central + 28)
            central += 46 + name + extra + comment
    path.write_bytes(raw)
    return expected


def check_end_record_comments(root, run, page):
    signature = b"PK\x05\x06"
    comment = b"catalog note: " + signature + b" is plain text inside this comment"
    payload = b"the expected member content and its searchable marker"
    for label, prefix, note, count in (
        ("ordinary", b"", comment.rjust(65535, b"."), 1),
        ("prefix", b"ordinary preamble\n", comment, 1),
        ("empty", b"", comment, 0),
        ("empty-record-in-comment", b"", b"catalog note: " + signature + bytes(18), 1),
        ("zip64", b"", comment, 1),
    ):
        path = root / (label + "-comment.zip")
        with patch.object(zipfile, "ZIP64_LIMIT", 32 if label == "zip64" else zipfile.ZIP64_LIMIT):
            with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
                if count:
                    archive.writestr("note.txt", payload)
                archive.comment = note
        raw = path.read_bytes()
        assert (b"PK\x06\x06" in raw) == (label == "zip64")
        if prefix:
            path.write_bytes(prefix + raw)
        listing = page(path)
        assert listing["total"] == count and [e["name"] for e in listing["members"]] == ["note.txt"] * count, label
        if count:
            result = json.loads(run(path, "--zip-member=0", "--search=marker", "--json").stdout)
            assert (result["zip_member_name"], result["offset"]) == ("note.txt", payload.index(b"marker"))
        else:
            failure = run(path, "--zip-member=0", "--search=marker", "--json-errors", status=3)
            assert "contains 0 members" in json.loads(failure.stderr)["error"]["message"]
        for flags in ((), ("--extract",)):
            report = json.loads(run(path, "--json", *flags).stdout)
            assert report["format"] == "ZIP" and report["members"] == count, (label, report)
            if flags:
                assert report["verified_files"] == count
                if count:
                    assert (Path(report["output_directory"]) / "note.txt").read_bytes() == payload


def main():
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root / "目录.zip"
        cache = root / "cache"
        env = dict(os.environ, DFA_CACHE=str(cache))
        entries = make_archive(path)
        count = len(entries)

        def run(target, *args, status=0):
            proc = subprocess.run([binary, target, *args], env=env, capture_output=True, timeout=30)
            assert proc.returncode == status, (args, proc.returncode, proc.stdout[:1000], proc.stderr[:1000])
            if status == 0:
                assert not proc.stderr, proc.stderr
            return proc

        def page(target, *args):
            return json.loads(run(target, "--zip-list", "--json", *args).stdout)

        first = page(path)
        assert first["total"] == count and first["members"] == entries[:32] and first["next_skip"] == 32
        assert page(path, "--report-lang=zh") == first
        wide = page(path, "--zip-limit=256")
        assert wide["members"] == entries[:256] and wide["next_skip"] == 256
        tail = page(path, f"--zip-skip={wide['next_skip']}")
        assert tail["total"] == count and tail["members"] == entries[256:] and "next_skip" not in tail
        for skip in (count, count + 1, 4294967295):
            end = page(path, f"--zip-skip={skip}")
            assert end["total"] == count and end["members"] == [] and "next_skip" not in end
        with zipfile.ZipFile(root / "empty.zip", "w"):
            pass
        empty = page(root / "empty.zip")
        assert empty["total"] == 0 and empty["members"] == [] and "next_skip" not in empty
        prefixed = root / "prefixed.dat"
        prefixed.write_bytes(b"plain text preamble\n" + path.read_bytes())
        assert page(prefixed) == first
        long_names = root / "long-names.zip"
        names = [letter * 40000 for letter in "abc"]
        with zipfile.ZipFile(long_names, "w") as archive:
            for name in names:
                archive.writestr(name, b"")
        skip = 0
        for i, name in enumerate(names):
            item = page(long_names, f"--zip-skip={skip}")
            assert item["total"] == 3 and [(r["index"], r["name"]) for r in item["members"]] == [(i, name)]
            if i + 1 < len(names):
                skip = item["next_skip"]
                assert skip == i + 1
            else:
                assert "next_skip" not in item
        legacy = root / "legacy.zip"
        placeholder = b"X" * 24000
        with zipfile.ZipFile(legacy, "w") as archive:
            archive.writestr(placeholder.decode("ascii"), b"")
            archive.writestr("cafX.txt", b"coffee")
        raw = legacy.read_bytes().replace(placeholder, b"\xb0" * len(placeholder)).replace(b"cafX.txt", b"caf\x82.txt")
        legacy.write_bytes(raw)
        oversized = page(legacy)
        assert [row["name"] for row in oversized["members"]] == ["░" * len(placeholder)]
        assert oversized["next_skip"] == 1 and page(legacy, "--zip-skip=1")["members"][0]["name"] == "café.txt"
        for language in ("en", "zh"):
            lines = run(path, "--zip-list", "--zip-skip=1", "--zip-limit=1",
                        "--report-lang=" + language).stdout.decode().splitlines()
            assert any("重复🌱/same.txt" in line and re.search(r"(?<!\d)1(?!\d)", line) for line in lines), lines
            assert all("damaged.txt" not in line for line in lines)
        assert not list(cache.rglob("*.bin")) and not Path(str(path) + ".dfa").exists()
        assert b"page-259.txt" not in run(path).stdout

        for index, word in ((1, "first-hit"), (2, "second-hit")):
            row = json.loads(run(path, f"--zip-member={index}", "--search=" + word, "--json").stdout)
            assert row["zip_member"] == index and row["zip_member_name"] == first["members"][index]["name"]
            assert row["offset"] == 0
        for flags in (("--zip-limit=1",), ("--zip-skip=0",), ("--zip-list", "--zip-limit=0"),
                      ("--zip-list", "--zip-limit=257"), ("--zip-list", "--zip-skip=-1"),
                      ("--zip-list", "--zip-skip=4294967296"), ("--zip-list", "--extract"),
                      ("--zip-list", "--header"), ("--zip-list", "--search=data"),
                      ("--zip-list", "--zip-member=1"), ("--zip-list", "--asm=entry")):
            error = run(path, *flags, "--json-errors", status=2)
            assert not error.stdout and json.loads(error.stderr)["error"]["message"]
        plain = root / "plain.txt"
        plain.write_text("ordinary text", encoding="utf-8")
        invalid = run(plain, "--zip-list", "--json-errors", status=3)
        assert not invalid.stdout and json.loads(invalid.stderr)["error"]["message"]
        check_end_record_comments(root, run, page)
    print("[PASS] ZIP directory pagination, identity, metadata-only listing and option contract")


if __name__ == "__main__":
    main()
