# Ordinary unsigned quotient from an already decoded high product

## Why

The default answer for a real `libdeflate_deflate_compress_bound` at `+0x9f80`
left the worst-case size calculation as a hexadecimal multiplier, an unsigned
wide product, and a shift. The width and order were correct, but the divisor
was not visible. This changes only the compact explanation; it does not add
a typed argument, infer a return signature, or change the analyzed program.

## Proof and boundaries

- On the existing guarded arm the actual instructions are `+0x9f99` (load
  the reciprocal into RAX), `+0x9fa3` (unsigned `MUL RDX`), and `+0x9fa6`
  (logical `SHR RDX,10`). The same full RDX becomes
  `u64(old_rdx) / 5000`, printed as `rdx=u64(rdx)/0x1388`. For `m=0x346dc5d63886594b`,
  `5000*m-2^74=216`, so the existing `high_divisor` certificate holds for
  every unsigned 64-bit input, not just the usual size range.
- The low product in RAX has no reader before the actual independent full
  overwrite `+0x9faa lea rax,[rdx+rdx*4]`. The Explain row for that overwrite
  stays in place, and so do the original condition, fallback and final
  `+0x9fae ADD RAX,RSI`. In particular the wrapped `RSI+4999` and the
  unsigned threshold are not replaced by a source-level domain check.
- Use only an exact ELF owner, original local rows and proven physical GPR
  widths. A low-half read or address use, live flags, alternate entry,
  signed product, narrowing/zero-effective shift, or potentially faulting
  overwrite leaves the old answer alone. Two fixed right shifts may share
  the same proof; a decoded NOP neither defines a value nor crosses a join.
  Bookkeeping is bounded by 8 decoded steps per attempt and 32 local lookahead steps
  per body; it does not decode instructions or add a CFG traversal.

## Verification

```sh
ctest --test-dir BUILD -R '^native_returns$' --no-tests=error --output-on-failure
ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --no-tests=error --output-on-failure --output-junit cpu.xml
printf 'explain 9f80\nfunction-asm 9f80 64\ndecompile 9f80 64\nfields 9f80\nexplain 9f80\n' |
  BUILD/dfa LIBDEFLATE --session --gpu=off
# Repeat with --session-compact.
```

The old answer used 238 bytes normally and 234 in compact sessions, including
the terminal newline. The candidate used 196 and 192 respectively: 42 fewer
printed bytes in both modes, with no change to paging. Repeated answers and
the independent assembly, Decompile and Fields replies were checked against
their original bytes. This is not a token-count or latency measurement.

The real ELF used here has SHA-256
`1f21f19cb8406b030cdf01b598ff399e084618e53164b56c813d8c2cd6e88aca`.
Independent Brotli size math at `+0x44a20` and the libdeflate zlib size wrapper
at `+0xd660` provide already-correct controls, byte-for-byte in both modes. The registered
`native_returns` passed (1/1) after its original decimal spelling assertions
were corrected to the established hexadecimal integer spelling; the compiled
candidate did not change. Fifteen generated ELF cases check both modes,
including a different reciprocal (10), two composed shifts, a real dword kill,
live flags, a partial kill and a second entry into the shift. The fixtures are
read by DFA, never executed. This is a GCC 14 Linux compatibility build, not
an unmodified-main or multi-platform test. The final serial CPU selection
passed 52/52 with no skips; `standalone`, `gpu_decode_unit` and
`analysis_gpu_on` were not run. JUnit SHA-256:
`b63d866978bdf59e66308e5265af809072565b0a3714ec08fee9ae8553916c13`.
The analyzed binary is unchanged.
