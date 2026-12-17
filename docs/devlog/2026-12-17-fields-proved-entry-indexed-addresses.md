# Report proved indexed accesses even when address setup splits the roots

## What changes

An ordinary ELF Fields query now observes a physical entry base plus one
proved sign- or zero-extended 32-bit entry index, optional power-of-two
scale, and displacement. Common scalar instructions split and recombine the
same address (integer ADD, LEA, exchanged SIB slots); no name, structure
layout, valid index range, loaded value, or execution guarantee is inferred.
An access is still anchored to its original instruction and width, not to
the addressing step or the width of the destination register.

The existing scan's owner must exactly match an unambiguous, continuous
straight-line function range. Unknown/implicit writes invalidate stale
facts; ambiguous paths, fragments and 32-bit wrapping addresses do not
establish this relation. The small side table does not alter pointer facts,
inferred layouts, field counters, callee propagation, or Explain. Existing
observations at the same RVA win; when no new row survives, the old ordering
is unchanged. Reads and writes in Fields are observations, not claims of
must-execution.

## Real check

Inputs: stripped FluidSynth `libfluidsynth.so.3`, SHA-256
`86a8abaa8069b83b1026cdabf75229948b7ad0d750d5444dffaabc9af24bd63a`.
The FDE ranges are `[0x4d790,0x4d7ba)` and `[0x4d7c0,0x4d7d9)`. On both A/B
builds run `dfa LIB --fields=4d790 --gpu=off --json` and the corresponding
`4d7c0` query; compare `--explain` and `--function-asm` at both entry RVAs.

| Entry | Original access | Observed address and width |
| --- | --- | --- |
| +4d790 | +4d7a2 | base + 32 × sign-extended index + 0x640, read64 |
| +4d790 | +4d7aa | same indexed base + 0x638, write8 |
| +4d790 | +4d7b1 | same indexed base + 0x640, write64 |
| +4d7c0 | +4d7cf | same indexed base + 0x640, read64 (conversion result is narrower, but the load is not) |

Previously both Fields answers had no confirmed fields. Both exact
ordinary Explain and raw assembly answers remain byte-identical. The test
does not execute the library.

## Independent gates and cost

Registered untyped ELF fixtures cover signed ADD setup, exchanged SIB,
LEA/copy, zero extension and widths; missing owner, branch, doubled root,
reloaded alias, implicit/partial writes, and addr32 reject unproved entry
attribution. Ten independently compiled GCC 14 and Zig Clang 0.15.2 cases
preserve existing observations, the ordinary and assembly answers, and
the old fail-closed conditional/addr32 boundaries (bitwise A/B unchanged).

Exact draft composition: selected Linux CPU **52/52** on Release builds
with the same local GCC14 portability shim on both. Test command:
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`.
Standalone, Windows and GPU gates are not covered by that count.

Compact first JSON, including newline, increases from 68 to 297 bytes
for the three new rows, and 68 to 154 bytes for the single new row. An
interleaved A/A and A/B screen pinned one CPU: 32 fresh processes per side
with 24 repeated queries each, OS file cache not flushed. Fields cold p50 was
2.45→2.57 ms and 2.50→2.62 ms; warm p50 8.4→9.0 µs and 8.2→8.8 µs.
Cold/warm p95 variation overlapped the same-build controls; no reliable
latency gain or token-count claim. The unchanged ordinary control had the
same JSON and median warm 9.1→9.5 µs. Revert this change alone to recover
the old Fields behaviour; no other PR is required.
