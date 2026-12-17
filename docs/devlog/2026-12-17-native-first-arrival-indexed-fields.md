# First-arrival indexed field reads

For an untyped x86-64 ELF, `fields` could list the descriptor reads without listing the first data read in a nested matrix loop. In GSL this hid which backing array the function actually reads. The ordinary Explain view already showed the floating comparison and did not change.

The affected GSL 2.x binary, `libgsl.so.28.0.0`, has SHA-256 `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`.

| Function RVA | Original pointer load | Original element read | New first-pass field |
|---|---|---|---|
| `+1222a0` (`gsl_matrix_isnull`) | `+1222b9` | `+1222cd`, UCOMISD m64 | `*(arg1+0x18)+0x0 read64` |
| `+122580` (`gsl_matrix_float_isnull`) | `+122599` | `+1225ad`, UCOMISS m32 | `*(arg1+0x18)+0x0 read32` |

In each case both dimensions must pass the original guards. An exact dword definition zeros the row index before LEA and another zeros the column index before the real memory operand. Each reply adds one original access after the four old rows, with its load witness and `first pass, if entered` qualifier. This does not claim a read for empty dimensions, any particular value or declaration, or the addresses of later iterations.

## Implementation and limits

Use the existing first-pass CFG and exact reaching-definition IDs. A zero index needs a full-register definition; a copy preserves the ID, but two different writers (even both zero) do not supply the same proof at a join. An unresolved transfer, call, alternate entry, or residual backward edge prevents the new evidence. The tracked address flows only from the original loaded base through the proved LEA to the real read. It is not entered into definite pointer state, a global index cache, field naming or call forwarding.

Only explicit Fields work that already entered the initial replay can use this. Up to 32 candidate sites and eight appended rows are admitted. The proof does not add a decode or CFG pass. It does add bounded bookkeeping to an eligible pass; its latency, token and memory effects were not measured.

## Validation

- Debian 13 x86-64, GCC 14.2 Release, both CLIs built with the same local `ExceptionRootScan::Personality` compatibility shim. Both GSL widths passed ordinary and compact session checks, including continuation and warm reuse. Old field rows, ordinary Explain and assembly were unchanged. These are two sites in one library, not two independent positive projects.
- The existing GSL vector control stayed unchanged. Independent negative controls were LAPACK `iladlc_` and Open CASCADE `SetTolerance`/`IsSolutionReached`. The Open CASCADE routines adjust their loaded bases by an unknown lower bound and start the element index at one; all eight Fields/Explain reply frames remained byte-identical.
- Synthetic controls cover a complete zero write and copies, competing zero writers, partial writes, a nonzero index, and nine original reads with an eight-row evidence cap. The five old rows retain their order, and the default page and continuation recover the same answers.
- The final registered test passed as part of the 52 selected CPU tests (0 failures, 0 skips). CLI SHA-256 `6a095c9f023d79a1d9a05e9eab726fccd68ad66a387096db8d106b5670b87305`; final JUnit SHA-256 `ad730b649e9089f27281fec93a0cb646da159fed5bc5f87d39e2685c37ed13a6`. No analysis target was executed. This is not unmodified main, full GPU coverage, or a timing claim.

```sh
for mode in --session --session-compact; do
  printf '%s\n' 'fields 1222a0' 'explain 1222a0' 'function-asm 1222a0 80' \
    'fields 122580' 'explain 122580' 'function-asm 122580 80' |
    "$CLI" "$GSL_ELF" --gpu=off "$mode"
done
ctest --test-dir "$BUILD" -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit selected.xml
```
