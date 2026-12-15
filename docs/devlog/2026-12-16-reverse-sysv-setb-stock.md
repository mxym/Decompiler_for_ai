# Strict SysV byte comparison with reversed load order

## Problem and scope

When a short SysV x86-64 leaf loads a field from argument 2 first and then compares it against a field from argument 1 using `SETB`, two fields declared as `i8` could render as `u8(f->limit) < m->code`. With raw bytes 1 and 255, the unsigned machine comparison is true, while comparing the right operand as −1 is false. The corrected output casts both operands to `u8`; it does not change the field declarations.

The fix is confined to a frameless five-instruction shape: load m8 into CL, clear EAX, compare CL against the other m8, SETB AL, and a near return. Both reads and their order are preserved. The reversed case does not apply on Win64, where a write to CL can alter the RCX argument pointer. No inclusive, signed or mixed-width variants are included. Mach-O has not been tested.

## What was tested

Stock Ubuntu 22.04.5 x86-64, GCC/G++ 11.4, CMake 3.22.1, GNU Make 4.3, Python 3.10.12, Release, no source shim. Base: `a68af956157ddd220fb9a1dff1e3b9706fca89e3`; tested code-and-test tree before adding this log: `234e1ac28b3a87d60b7a1f053c5cc31dcf34f940`. The base was built from an empty directory. Adding only this patch rebuilt one object; the other 81 had identical hashes.

- Both builds passed the two registered targeted CTests, no skips; the full suite was not run.
- The same new regression assertion failed on the base and passed on the candidate. The `fields`, `function-asm` and CL `origin` replies were byte-identical, including the two 8-bit read addresses.
- Independent static replay on two preselected ELF examples: 15 reply pairs. Only the Clang positive's `explain` and `decompile` changed, both at the right operand. Its reads at `+0x156c` and `+0x1571`, order and navigation anchors were unchanged. All seven replies on the GCC control were byte-identical. Neither example was executed.
- Timing, tokens and other platforms were not measured; this is a correctness fix.

## Reproduce and roll back

Run in separate base and candidate checkouts/build directories on the same toolchain:

```sh
cmake -S "$src" -B "$out" -G 'Unix Makefiles' \
  -DCMAKE_C_COMPILER=gcc-11 -DCMAKE_CXX_COMPILER=g++-11 \
  -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake --build "$out" --parallel 2
ctest --test-dir "$out" --show-only=json-v1
ctest --test-dir "$out" -R '^(native_stack_inputs|native_scalar_ssa)$' \
  -j1 --timeout 60 --no-tests=error --output-on-failure
```

Confirm that both named tests are registered. To isolate the regression, run the candidate test helper's `check_reverse_byte_order` with each already-built CLI. Revert the PR commit to restore the old behavior. The earlier forward byte-comparison handling is already on main; there are no stacked PR dependencies.
