# Preserve distinct read evidence for a short direct callee result

## Scope

An explicit Origin query could already resolve the last producer of a
short direct call result but not every preceding physical operand read.
Record a small, query-local witness during the original callee decode:
at most 12 recognized straight-line instructions, without a global
index, persistent cache, another decode pass, or extra graph traversal.
For the requested EAX or RAX result, backward bit demand respects actual
GPR width, 32-bit clearing, signed and unsigned extension, immediate
left shifts, and the bounded OR and low-product dataflow. Unrecognized
or changed base, memory writes, unknown encodings, shifts or input widths
stop the witness. Require an already matched physical base and an
original read from that callee in the answer. If the witness cannot fit
the old line limit it leaves the answer untouched.

The newly shown rows are the original instructions and **physical
reads on the modeled route**, not a claim that each bit necessarily
affects a particular runtime result. Do not collapse adjacent reads,
infer an ABI signature, materialize caller values, or erase the existing
`partial callee inputs` scope. Ordinary Explain is not changed.

## Real checks

| Analysis query | Earlier evidence retained | Newly shown original reads |
| --- | --- | --- |
| WebPMux `origin 66ee,eax` after +66e5 | +7029 signed m8 at RDI+3 and caller's +66dd base setup | +7014/+7018/+7024 separate signed m8 |
| WebPMux `origin 6115,eax` after +6110 | +7029 and this caller's different +610a base setup | same three callee instructions, without inheriting the other caller's setup |
| mpg123 `origin 19b3c,rax` after +19b34 | multiply chain, +d20b signed m32 at +0x6f20, and the original RDI chain | +d204 signed m32 at +0x6f1c; RSI stays unresolved |

Use the stripped x86-64 Linux `libwebpmux.so.3` (SHA-256
`ee1bd367a626ef8e05867b27b227619ba6ae3c0345d4e80aaa99ce76c762a772`)
and `libmpg123.so.0` (SHA-256
`b5963c5d72f19d4c86010150277a9630a13ce784b4f8af27659b66b69b25b3b8`).
Send the above commands to `dfa LIB --session --json --gpu=off`; repeat
in compact mode and with Origin before and after Explain. A two-line
budget and AX/AL origin requests remain unchanged. No target was run.

## Verification and cost

Registered `native_elf_split` covers two distinct callers of the same
helper and a third helper whose later 32-bit result discards two 64-bit
shifted operands. Five separately authored ELF groups cover four
separate byte reads, actual writes between same-address reads, unknown
CL, a shifted operand discarded by a narrower result, and mixed-width
multiplication, all with ordinary/compact and query-order comparisons.
The exact combined Linux CPU Release candidate passed 52/52 selected
tests:
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`.
Same local GCC14 compatibility shim on both revisions; it is not part
of the change. Standalone, GPU, Windows and hosted CI were not covered.

A CPU-pinned interleaved A/A and A/B screen used 32 fresh processes per
case and side and 24 warm repeats, without flushing OS file caches.
First compact JSON was 416→604 bytes for WebPMux and 447→516 for mpg123.
Warm p95 41.3→41.8 and 36.5→39.4 µs, with same-build variation in the
same range; no speedup or token count is claimed. WebPMux ordinary
control stayed byte-identical (230 B in compact mode). The gain is
missing physical source evidence in one explicit query. Revert this
commit alone to restore the earlier explicit Origin evidence.
