# Reuse a rounded floating-point value without recomputing it

A scalar operation can consume the same already-rounded value twice. The former leaf evaluator refused that overlap rather than duplicate an operation. That kept the answer correct, but returned assembly instead of the arithmetic. The new path binds the first result at its original PC and uses the same value twice. It reuses the existing ordered rows and stops at the existing effect and output limits.

The proof is limited to complete ordinary SysV ELF register-only leaves. It requires the same physical low-lane version and width, with no other unrepresented effect when the binding starts. It does not infer equivalence from text, cross a branch, move a memory read, or discard an unrelated XMM1 write. ELF loader entries, explicit Projects, and active floating-return metadata take the old path. No reassociation, replacement by `pow`, or new rounding-mode assumption is made.

## Real program

Stripped x86-64 GNU GSL `libgsl.so.28.0.0`, build ID `36b54413461e0f311d9eca4efda9c457821c9f22`, SHA-256 `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`. No Project, debug info, or manual signature was used.

- `gsl_pow_4` at `+0x21f760`: two original MULSDs at `+0x21f764` and `+0x21f768`. The new answer names the first result at `+0x21f764`, then returns `v1 * v1`. Four assembly rows become two value rows; JSON including LF goes from 121 to 132 bytes.
- `gsl_pow_5` at `+0x21f770`: MULSDs at `+0x21f778`, `+0x21f77c`, and `+0x21f780`. The new answer binds the first product, squares that value, then multiplies the square by the original input. Six assembly rows become three value rows; JSON goes from 158 to 152 bytes.
- `--explain=21f750` is inside `gsl_pow_3` and reports the entry at `+0x21f740`. Its 140-byte answer is byte-identical. Its two operations do not consume a shared rounded version twice.

The old answers were correct machine listings, not wrong numeric results. The gain is the complete order-preserving return expression on the first answer. Byte counts are serialized output size, not token or latency measurements.

## Reproduce

Use two out-of-tree Release builds of the same source base, before and after this change. The measurements above used the same Debian GCC 14.2.0 compatibility shim on both builds, with a CPU DFA query. They are not an unmodified-main or multi-platform result. Use the exact library SHA above.

```sh
for at in 21f760 21f770 21f750; do
    "$DFA_BEFORE" "$GSL_ELF" "--explain=$at" --gpu=off --json > "$at.before.json"
    "$DFA_AFTER" "$GSL_ELF" "--explain=$at" --gpu=off --json > "$at.after.json"
done
cmp 21f750.before.json 21f750.after.json
ctest --test-dir "$BUILD_AFTER" -R '^native_(elf|elf_split|returns|scalar_ssa)$' \
    --no-tests=error --output-on-failure --output-junit scalar-rounding.xml
```

The selected gate passed 4/4 of 55 registered tests with no failures or skips. The no-declaration fixture covers f32/f64, a copied value across a NOP, and pagination back to the actual producer and consumer instructions. Its controls preserve the original instructions for a memory operand, a different rounded value, an independent floating-point operation, a branch, an independent XMM1 write, and an ELF loader entry. Only DFA performs static queries on the test artifacts; no analyzed routines ran. Roll back by reverting this change and its regression.

## Exact PR #22 composition

Rebased independently onto existing draft #22 head `20b951342da39ea312538e0a503378428600f2e4`, without #14 or any other draft. The 52 selected CPU tests passed (standalone and two GPU checks excluded; not hosted CI), CLI SHA-256 `2adeaf19ab68e743451f6dde39cab6e126f9ad2ac3ee0032d1c8a8a078612467`, JUnit SHA-256 `ce2d5fe749a5715533d570445c13ef4ed067fdb4d2a739ee98e4a49e55d9dec4`. The two improved GSL replies and the pow3 negative matched the isolated replies byte-for-byte (pow3's +21f740 and +21f750 were also identical). Prior ALGLIB +15aea0 explanation and raw view and GNU Fortran +2ba4f0 matched the existing draft byte-for-byte. Independent ALGLIB +15af10 still preserves the distinct low XMM1 and XMM0 computations (213 bytes, SHA-256 `7849b76bd0d26605497dede66898da1b2ab04a85bbada0707d2f31defa289edc`).
