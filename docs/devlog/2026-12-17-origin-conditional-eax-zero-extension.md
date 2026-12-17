# Conditional EAX return provenance after SETcc

## Defect and scope

A direct helper can construct EAX by clearing it and then writing the low byte with SETcc. The old conditional Origin machinery can give the AL source from each returning route, yet fails the same query for EAX: the EAX trace stops on the partial write and rejects the entire set of return candidates. A prior whole-register write does not in general prove the unwritten bytes are zero.

The change tracks the exact helpful zeroing fact within each already-inspected conditional return route. A decoded self-XOR of EAX establishes zero; an unconditional SETcc AL may replace only the low byte. Other writes to the accumulator invalidate the witness. The old complete EAX definition and normal return checks still apply. Only a qualified EAX return traces AL and reports the zero-extension; the CALL and intervening flag, guard and load evidence survive. AX, RAX, AH and AL queries retain their previous behavior. There is no new callee walk, cross-call memo, or inferred argument or return type. Resolving a previously rejected route can run its existing operand provenance work, so there is no claim of identical runtime work.

## Reproduction

Use a CPU static-analysis build of DFA, and do not load or execute the input binary. Development ELF: Debian libmp3lame.so.0, SHA-256 `98d0d7579c760053242a1deac2ebe335b8f8636f44235580f05b732f5fa207bb`, no supplied debug companion. From the matching ELF:

```sh
printf '%s\n' 'explain 11d10' 'origin 11d25,al' 'origin 11d25,eax' 'origin 11d38,al' 'origin 11d38,eax' |
  dfa libmp3lame.so.0 --session --json --gpu=off
```

The original Explain covers both CALLs: +11d20→+10b90 and +11d33→+10bb0. Baseline AL Origin lists two and three returning routes respectively, while the matching EAX origins report unresolved. The first helper tests a 32-bit field only after a nonnull test. The second has a different pointer sourced at +11d29, first compares a 64-bit field and only on its successful arm reads and tests a second 32-bit field. Any evidence is conditional on the specified branch outcomes and normal completion of memory reads. No value is predicted for a particular runtime invocation.

## Regression and status

`native_origin_slots` synthesizes a Win64 test image without executing it. Two CALL sites to the same two-arm helper supply different EDX values (17 and 53), with the original CALL addresses and flags retained. A second helper writes nonzero AH in just one route and must not produce a zero-extension for EAX. Both positive EAX results must retain precisely the AL evidence after removal of the two explicit zero-extension annotations. Reverse query order must be equivalent. Original untouched AL/AX/AH/RAX and default Explain are also covered by the separate A/B comparison. The first failing baseline assertion is the missing EAX result rather than a failed generator; fifteen original static fixture requests were inspected.

An independently built candidate (CLI SHA-256 prefix `1b2ade96`) recovered both LAME EAX origins: two and three validated returning routes, respectively. The corresponding SETcc arms explicitly retain the AL zero-extension; original AL answers match field for field and unresolved RAX answers are unchanged. The registered fixture and the exact combined selected Linux CPU suite passed **52/52**. Reproduce with `ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`. Both builds used the same local GCC14 compatibility shim; this is not Windows, GPU or hosted CI coverage. The real cases and separately assembled controlled ELF passed with GCC and Zig/Clang drivers (not different natural optimizer outputs). A separately authored four-wrapper blind matrix confirmed per-arm high-bit refusal, flag-writer changes, query order and site distinction. No compiler-population or overall argument-recovery claim.

## Measurement and rollback

An interleaved A/A and A/B screen ran on one pinned CPU with 32 fresh
analyzer processes per case and side, each followed by 24 repeat queries.
The OS file cache was not flushed. Compact first JSON (including LF)
increased from 157 to 476 and 829 bytes, respectively. Warm median for
the two explicit EAX Origin queries went 8.4→12.9 µs and 11.7→19.4 µs
(p95 21.6→32.0 and 24.9→49.5 µs). Fresh process p95 varied at millisecond
scale; no latency gain is claimed. The ordinary Explain control stayed
369 bytes, with 6.6 µs warm median on both sides. Bytes are not tokens.

This supplies evidence the explicit query could not previously produce.
Revert this change alone to restore the earlier Origin behaviour; the
separately tested YMM stack-source change does not depend on it.
