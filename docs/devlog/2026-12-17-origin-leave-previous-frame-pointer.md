# Trace the pre-LEAVE frame pointer in explicit stack Origin queries

## Change and limits

Before an owned normal near RET, a standard unprefixed x86-64 LEAVE supplies
the new stack pointer from the **old** RBP plus eight. The popped RBP value is
not its source. Retain the original LEAVE instruction and follow the old RBP
through the existing bounded Origin history. This does not infer an entry
stack offset, a signature, an exception outcome, or a unique source at a join.
If the answer assumes preserved SysV registers across calls, retain the
existing explicit callee-save assumption.

Only a normal whole-function ELF/SysV Origin request for full RSP can qualify.
Reuse the already-proved function-home range; a preceding zero-size symbol,
an explicit fragment, partial/overlapping CFG, resumed range, or unproved
external/switch entry does not qualify. The current predecessor history must
actually contain the adjacent LEAVE. A branch bypassing the LEAVE cannot
borrow the relationship. No new disassembly or function lookup is introduced;
a qualifying Origin does additional work in the existing bounded source walk.

## Reproduction and observed results

Send `origin 3e99f3,rsp` to `dfa libSvtAv1Enc.so.2 --session --json --gpu=off`
(SHA-256 `48713dd9caf08909462bad0274cc9d9b249ccf836a9be72fd731f8d8096c4d35`).
The old explicit answer shows only `+3e99f2 leave`. The new answer identifies
the relation and the existing invariant's true upstream instructions
(`+3e98f1 mov rbp,rsp`, `+3e98e4 push rbp`). The same request after ordinary
Explain and original assembly answers identically; those queries and
`origin 3e99f2,rbp` are byte-identical across A/B.

Independent stripped library controls, additionally checked against the actual
C9/C3 instructions and the previous version's separate pre-LEAVE RBP query:

| Library | RET RVAs with retained RBP source evidence |
| --- | --- |
| libjxl.so.0.11 | 2ac08, 2b65f |
| libaom.so.3 | 16c4db, 16c8dd, 16cb40 |
| libopus.so.0 | 133e6, 552a2 |
| libvorbis.so.0 | b613, b6dc |

libjxl `1c23e` separately reports its original partial path and is byte-identical.
This is a targeted sample of explicit Origin questions, not an estimate of how
often ordinary Explain or all binaries improve.

## Verification and cost

Linux GCC14 Release with an identical portability shim on both sides (shim not
in this change). selected CPU checks **52/52**:
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`.
No claim about Windows, GPU, or hosted CI. Registered regressions cover a
normal loop, narrow prefixed LEAVE, bypass, partial CFG, replacement RBP and a
zero-size symbol that cannot prove ownership. A separate assembled ELF
confirmed both predecessor RBP writers remain, an actually bypassed or
partial RET and two explicit fragment ranges are byte-identical to A, and a
complete simple LEAVE follows the true LEA. No analysed program was executed.

SVT origin JSON increases 92→193 bytes. An interleaved CPU-pinned A/A and A/B
screen used 32 fresh helper processes per case/side, 24 repeated commands per
process, with OS file caches left alone. A/B fresh p50/p95 1.632/2.390 →
1.739/2.070 ms is too noisy for a cold speed claim. Warm p50/p95 increases
5.8/14.3 → 15.3/27.9 μs for the richer query; the neighbouring explicit RBP
control is unchanged at 15.1 μs median. No new token-count measurement.
Revert this commit alone to restore earlier Origin behaviour; the prior draft
does not depend on this change.
