# Carry a proved local return value into the next physical call setup

## What changed

On two stripped OpenEXRCore wrappers, original Explain showed a direct
producer and then `r8=rax` at a second call. The caller really copies
the producer's RAX in its exact runtime-owned path, and the downstream
callee reads R8. The producer's MOV EAX defines the full register, so
the first reply can give `r8=0x1c001c` without a second Origin query.
The original calls, other writes, conditions and pagination remain.
AVFILTER has the same machine-level case for `esi=0xb` on page six.
JPEG's similar-looking producer lacks the required ownership; it stays
unchanged.

Only selected Explain rows already showing an adjacent physical direct
CALL and an eligible setup enter this fallback. It permits at most two
bounded proofs per page, each on an exact runtime range ≤32 bytes
and up to six decoded callee operations. It reuses the integer leaf
transfer but adds work; it does not reuse the older layout result
as evidence of the value. The decoder cannot go beyond the same
immutable runtime range: it sees only remaining bytes of that slice.
Partial writes, unknown calls, merged entries, and hidden/decorated rows
are refused. No pointer, type, signature or consumer-result inference.

## Reproduce and validate

On the input libraries below and with CPU mode, send `explain 12e70`
or `explain 12f20` to `dfa libOpenEXRCore-3_1.so.30 --session --gpu=off`.
On the old version, follow with `origin 12e9d,rax` or
`origin 12f4d,rax`, respectively. Repeat with `--session-compact`.
For AVFILTER use `explain 64fdb0`, then five `next` requests; the
same physical downstream call remains and the late setup shows 11.

Input SHA-256:
- OpenEXRCore: `8d514afbbc8cbc2b26a4b62391376af923e80cce540a8a1bb16f5536186f73cc`.
- AVFILTER: `6b8059d880ce28553ee5dd0621aa21bb6a88edfb4a02af41a7f99bacca798c7c`.
- JPEG control: `0928fd49fa79e10f72eb3276f1cf603d928201a628cd78e0118a2e9c01fd2dac`.

After a Release build, run
`ctest --test-dir build --output-on-failure -R '^native_callsite$'`.
The final exact CPU gate
`ctest --test-dir build --output-on-failure -E 'standalone|gpu_decode_unit|analysis_gpu_on'`
passed 52/52. Eighteen independent A/B generated comparisons include
the wider constant, partial return/copy invalidations, a merged entry,
and two short owners (one excluding RET, one truncating MOV). Original
raw and Origin checks stay exact; inspected binaries were not executed.
DFA SHA-256 `6a79430f5a202866356e672b69f732ce42485968aef744ca0daacabed8378648`.
Final JUnit `2a2585ea06c946a07dcaf9dadd7afb415c0944ded8a8e194f91039dd2c2adc3f`.

## Cost and observed benefit

In either wrapper, the full OpenEXR task goes from two queries to one:
572→397 printed JSON bytes normal and 570→395 compact, including
newlines. The first reply alone grows 392→397 or 390→395 bytes.

Local Linux x86-64 CPU timing, pinned to one core (64 randomized
A/B pairs with eight warmups, identical images and inputs; process
launch/request write to final reply newline). Warm queries repeat
the original Explain after one priming request. Guard A/A skips A/B
if median drift exceeds 7% or empirical P95 drift exceeds 15%.
The same single compact OpenEXR query runs median/P95
2.330/12.985→2.408/16.560 ms cold and 0.0159/0.0216→0.0207/0.0550 ms warm.
This shows extra cost on this request; the tails were noisy. Normal
same-query timing failed A/A and was not compared. Unchanged JPEG
output stays exact; its accepted median checks varied −1.9% to +0.3%.

For the *complete* OpenEXR answer (old Explain followed by Origin vs
new Explain alone), median/P95 is 3.170/3.478→2.871/3.362 ms cold
normal, 2.384/3.744→2.260/3.399 ms cold compact, and
0.118/0.159→0.0278/0.0397 ms warm compact. Warm normal failed A/A.
This is one local workload, not a speed or token claim for other
queries. No RSS or non-Linux comparison. Revert this change to remove
the selected fallback and its tests independently of earlier work.
