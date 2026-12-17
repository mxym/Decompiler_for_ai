# Fixed register bit edits keep the proven earlier source

## Problem

FFmpeg `av_add_stable` has a direct call at RVA `+62757` reached on the `RCX != 1` arm. At `+6274d`, `mov esi, ecx` supplies the call's low 32 bits and clears the old high bits. At `+62752`, `bts rsi, 0x20` sets bit 32. The same-image target, `av_mul_q` at `+713d0`, actually uses both 32-bit pieces of RSI in independent arithmetic. The old explicit `origin 62757,rsi` stopped at BTS, leaving the actual low-half source out of the answer.

## Change

Keep the original instruction evidence. For register-only immediate BTS, BTR and BTC in explicit integer Origin, follow the requested old slice when the edit is outside it or a BTC depends on the prior bit. When a set/clear falls inside a full 64-bit query at bit 32 or above, continue on the same backwards pass only if the first relevant writer is a definite explicit dword write. That proves the other high bits were zero and limits the follow-up to the low dword. Stop at a control transfer or ambiguous, implicit, partial, repeated or conflicting write. Do not apply this rule to RSP, register-selected index, or memory bit strings. It adds neither a second CFG scan nor a call/signature claim.

## Verification

Exact installed FFmpeg input: `libavutil.so.59.39.100`, SHA256 `f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2`. Static CPU query only; the observed binary was not executed. Both A and B were compatibility builds against a1207927 with the same unrelated GCC14 exception-pair initialization shim. B changes production Origin plus its registered regression.

```sh
printf 'origin 62757,rsi\n' | build/dfa /path/to/libavutil.so.59.39.100 --session --gpu=off
ctest --test-dir build -R '^(evidence_views|native_origin_joins|native_origin_slots)$' --no-tests=error --output-on-failure
```

- A: `+62752 bts rsi, 0x20`.
- B: the identical BTS row followed by `+6274d mov esi, ecx ; entry ecx (SysV integer arg4)`. The comparison is byte-for-byte equal after deleting the one new row from the parsed answer. Same predecessor scope, no truncation; JSON including LF grew from 99 to 168 bytes.
- CTest passed 3/3. Covered a non-adjacent writer, set/clear/toggle and AL/AH/32/64 slices, as well as fallback on ambiguous high bits, partial or conditional producer, implicit producer, unknown reaching source, register index, and memory target. An independent algebra check compared the live old bit masks for 13,056 supported width/bit combinations; 6,912 other combinations were conservatively declined. These mask counts are not program-level tests.
- Compatibility CLI identities A `dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`, B `61991e2c09b7ffe63aaa8eb52e0077ff8816477450d366cab1220ac468d67bba`. Real outputs SHA256 A `402cddd6e2a81c7c5c8acdb1317371b5247c8cce64b1d74f260433a08bcf12b4`, B `5c512be59d22e959c17e61a3f39223068b705a46bdb87ac4ea7e372ad9856ceb`.

This restores a real reaching value for an explicit query, not a complete source prototype, default-page coverage, or a speed improvement. Rollback: revert the localized Origin rule and its tests. No cache/schema change.
