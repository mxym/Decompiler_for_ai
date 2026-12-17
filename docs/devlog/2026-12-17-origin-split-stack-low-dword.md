# Preserve the low 32-bit input of a split stack return

In glibc `conjf`, a legacy MOVQ at +0x5f2e4 copies XMM0 into RAX. A
four-byte store at +0x5f2f8 uses only EAX; a separate four-byte store at
+0x5f2fc writes the other half of the stack slot. The final MOVQ at +0x5f302
reads both halves without making them the same value. Origin already showed
both stores and the earlier MOVQ but did not show the precise input slice
behind the first store.

The change carries the actual low-dword request through the existing typed
copy certificate and short untouched-prefix check. Only then does it
show `value: entry xmm0[0..31]`. The old whole-low-qword case is unchanged.
An intermediate GPR alias write, a prior XMM write, an uncertain or
overlapping stack write, or a different encoding does not acquire this
witness. It is physical bit provenance, not a source-language float
signature, a claim that all 64 bits came from the same input, or an
explanation of the other half.

## Verification

With glibc libm.so.6 SHA-256
`6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`:

```sh
printf '%s\n' 'origin 5f308,xmm0' 'explain 5f2e0' 'function-asm 5f2e0 32' \
  'origin 5f308,xmm0' | dfa /path/to/libm.so.6 --session --json --gpu=off
```

The Origin reply on the tested session grew from 500 to 549 JSON bytes
including LF, by adding only the single entry-low32 row at +0x5f2e0.
Original instruction anchors, both stores, the separate high-half chain
and its uncertainty remain unchanged. The ordinary Explain (222 bytes)
and raw assembly reply (450 bytes) are byte-identical; cold and warm Origin
agree. The library and generated fixtures are analyzed statically, never
executed. No latency or token improvement is claimed.

The exact integrated CPU candidate passed all **52/52** selected tests
and **3/3** focused tests. Five independent fixture groups passed. The
registered regression also covers two equivalent positive register forms,
an overwritten source lane, a partial GPR alias write, a different encoding,
and a byte overlap. Candidate CLI SHA-256:
`4a633d3e8172b9fe64a48236e6eb70f2a29dccab42f7a4e898dd4476c45a268a`.
CPU JUnit SHA-256:
`c5007989dc40015f0090ca3e7b78638b2c3201cc0e076ba2aead57c084aaa7e7`.

Independent real-code guard: both already verified LAME EAX Origins and
their ordinary/assembly replies remain byte-identical on the combined
branch. The selected Linux CPU Release command is
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`.
The same local GCC14 compatibility workaround was used in both builds,
not part of the product change. No Windows, GPU or hosted CI result.

A compact-mode A/A and A/B screen pinned one logical CPU, with 32 fresh
processes per case and side and 24 repeat commands each. File caches were
not flushed. Explicit Origin cold p50/p95 was 1.96/2.59→2.05/2.90 ms;
warm p50/p95 9.0/22.0→8.9/22.2 µs. These are within the scope of a small
screen, not a speedup. Ordinary Explain kept the same JSON; bytes are
not tokens. Revert this change alone to remove the precise low-dword
witness without undoing previous Origin changes.
