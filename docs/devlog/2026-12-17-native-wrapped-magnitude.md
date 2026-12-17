# Same-version fixed-width magnitude

## Change

Recover the ordinary scalar result when a machine sign-based select
chooses the same reaching (x) and its wrapped (0-x). The input facts
are original physical bit widths and a same-generation value proof,
not the function name or a guessed source-level type. A real write
assigns a distinct version; a same-width register copy may preserve
that version. A different writer, unknown flag producer, partial
register write or mismatched width cannot prove the simplification.

`abs_wrap32(x)` and `abs_wrap64(x)` mean the mathematical magnitude of
the signed low 32 or 64 bits, returned in those same unsigned bits.
For example, `abs_wrap32(0x80000000) == 0x80000000`. This is not C
`abs(INT_MIN)`, saturation, or checked overflow. The old compare/flag
state remains available to later instructions. No memory reads are
folded into this new proof. The original Explain scorer is unchanged.

## Verification

```sh
ctest --test-dir BUILD -R '^native_returns$' --no-tests=error --output-on-failure
printf 'explain 40d80\nfunction-asm 40d80 20\ndecompile 40d80 20\n' |
  BUILD/dfa LIBC --session --gpu=off
# Also compare LIBC +0x43990 and LIBFFTW +0x262e0 in both session modes.
```

Against #24 `a5b516bf` (tree `31e8bdbad59cb74725f2e46e5acff7d330cc83d1`),
Linux GCC 14 with the same local compatibility shim on A and B passed
38 mode/case streams. B CLI SHA-256 was
`5d1c989a1dd0851f589deaa7a2aec1f3e1d61f964fd7754dbd927a2cd06d0b2f`.
The 52 selected CPU tests all passed without failures or skips, including
the tracked `native_returns` regression. Reproduce this set with
`ctest --test-dir BUILD -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure --output-junit cpu.xml`
(JUnit SHA-256 `d4c2853d82035b3c408bdab0f9ee13cf0f9f3b203afde9696b31b958d133fb4c`). In both normal and compact mode, the real
glibc +0x40d80 first answer changed from four assembly instructions to
`return abs_wrap32(arg1)`: 114 to 139 printed bytes, including the
terminal newline. The already-correct glibc +0x43990 and FFTW +0x262e0
answers changed from the duplicated sign/negate expression to
`return abs_wrap64(arg1)`: 164 to 139 bytes each. The raw instruction
rows and addresses are unchanged (compact scope references resolve
to the same assembly scope). These are bytes, not tokens or latency.

The independent libgcc checked-magnitude control +0x5920 retained its
real overflow branch and nonreturning call entirely. Synthetic controls
cover both select polarities, equivalent register copies and a NOP,
`0-x`, different versions with the same-looking low bits, clobbered
flags, partial and mixed widths, and both physical same-address reads.
An additional fixture uses the original NEG sign flag after CMOV; it
retains the separate `SETS CL` and the pre-CMOV sign expression. The
tested targets and fixtures are never executed. There is no claim of
unmodified-main build, full suite coverage or broad magnitude recognition.

An independent holdout with a different physical temporary and final copy verified both 32-bit and 64-bit results in normal and compact sessions; physical raw and RET anchors stayed the same. Three negative shapes using a partial overwrite, a different input version, or an intervening FLAGS writer retained their complete prior responses byte for byte. The actual binaries in these tests were analyzed, not executed.
