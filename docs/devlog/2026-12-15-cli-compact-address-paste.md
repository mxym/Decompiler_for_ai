# CLI: Ambiguous addresses pasted from oversized compact pages

- Baseline: `fcf4b90ef2099de1c0a06e9797e7b695c1fe806e` (source tree `37a64c3e`)
- Standalone candidate tree on that baseline: `dff7712325daa837752cb281f68e760baf489add`
- Status: reproduced on real libraries; candidate tested in an isolated build; not merged

## Problem and reproduction

In a compact session, output RVAs are JSON numbers in decimal, while an unprefixed input can also denote a hexadecimal RVA. A numeric value from an oversized preceding result could evade the ambiguity check in a later slot of a batch, opening an unrelated function. With the matching system libgmp.so.10.5.0 (SHA-256 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2`), start DFA with `--session-compact --gpu=off` and run:

```text
function-asm 0xf8c0,0x51350,0x58620,0x42ea0,0x11680,0x66b50,0x4ff00,0x4bc20,0x32ca0,0x530c0 490
function-asm @1,64160 1
function-asm @1,dec:64160,@114,0x64160 1
```

The first query returns 4,900 rows, including row @114 with decimal RVA 64160 (hex 0xfaa0, in the function at 0xf8c0). The second query used to open the unrelated function at 0x64160 for its second slot. It should report ambiguity. The third query makes the intended interpretations explicit: the first three slots address the function at 0xf8c0; the last addresses the function at 0x64160. Run all three in the same session.

## Change and measured result

The candidate checks the ambiguous numeric tokens in the current request against the preceding oversized result, without keeping that result in history. It warns instead of choosing an interpretation. Independent libopus and libjpeg cases also reproduced the wrong jump. Explicit prefixes, row anchors, normal-size pages, and ordinary mode kept their previous behavior in the tested controls.

On Linux x86-64 with GNU 14.2, CMake 3.31.6, and Ninja 1.11.1, the integrated diagnostic tree `8b0d4a8d1ad116eaface32c10d806497921d509e` passed 41 CTest tests, skipped 2 GPU tests, and had 0 failures. That tree included two separate scalar candidates and a temporary build-compatibility shim. It was not an unmodified main build, a standalone run of this patch, or hosted CI. No speedup is claimed.

## Follow-up

Recheck the latest main for overlap or supersession. On a clean baseline, apply the standalone candidate and rerun the registered `evidence_views` test, the real-library reproductions, and the full suite. Oversized results are not promised persistent history after a different successful view is opened.
