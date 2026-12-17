# Preserve explicit field accesses through a SysV entry stack slot

The stripped LAPACK 3.12.1 double- and single-precision eigenvector routines read one full pointer from `[entry_rsp+8]`. Before this change, the fields view reported six register roots but omitted the memory accessed through that pointer. The original assembly already showed the pointer capture and every dependent instruction. The omitted effects are a 64-bit read and write in `dlaev2_`, and a 32-bit read and write in `slaev2_`; the pointer capture is 64 bits in both. The new root describes the actual sampled address, not a formal parameter number, source type, or a promise that it cannot alias another input.

## How the proof works

Reuse the explicit fields walk's decoded write effects and existing local CFG/def-use ordering. Capture only aligned, full-width reads from a verified entry stack coordinate in the ordinary entry prefix of a bounded, untyped SysV ELF. Renaming the register, forming an equivalent fixed address, or meeting the same pointer version across a branch keeps the witness. Different pointer definitions, prior overlapping or unknown-address writes, truncation, unknown stack changes, unproved control flow and additional entrances stop the proof. Calls, outgoing transfers, real loop array inference, indexed sampling and masked or conditional memory accesses remain on the old proof path. An earlier captured register value is never retroactively changed by rewriting the stack slot. No new pointer becomes a forwarded argument, and ordinary explain/assembly rendering is unchanged.

The fields row belongs to the first observed access. As before, a separate earliest read or write is identified when both occur; the `load@` anchor gives the original pointer capture. This does not turn these observed accesses into unconditional side effects.

| Static query | Capture | Newly included memory accesses |
| --- | --- | --- |
| `fields 251220` | `+251248`, m64 | `+251363` write64, `+2513f5` read64 |
| `fields 3ddfd0` | `+3ddff7`, m64 | `+3de0fa` write32, `+3de185` read32 |

## Reproduce

Use the same Release compiler and build settings for the parent and candidate. The focused check is `native_fields`; it builds synthetic bounded ELF images as data and runs static CPU queries. It checks both widths, alternate register/address forms, equal and different joins, stale and overwritten slot values, legacy array/index controls, and masked versus plain effects at the same address. No generated or real analysis target is executed.

```sh
ctest --test-dir build -R '^native_fields$' --no-tests=error --output-on-failure --output-junit directed.xml

lapack=/usr/lib/x86_64-linux-gnu/liblapack.so.3
sha256sum "$lapack" "$DFA"
"$DFA" "$lapack" --fields=251220 --gpu=off --json
"$DFA" "$lapack" --fields=3ddfd0 --gpu=off --json
"$DFA" "$lapack" --function-asm=251220,3ddfd0 --native-limit=192 --gpu=off --json
```

Reference ELF SHA256: `7efae004d2cafae3d37c7690bbf3c1ad9e4cd01db01c125755d2db74f7a565b1` (build ID `248202d7b9e927992d866937c06097764eaad15f`). No Project, DWARF, or static symbol table was used; dynamic exports supplied the function bounds. A and B used the same one-line local GCC 14 build-compatibility adjustment, outside the product diff. The two routines come from one release/compiler family; this is not a multi-compiler, general ABI-recovery, latency, or token claim. Revert only this commit to restore the original fields behavior.

In the isolated V3 candidate (`634450b73de1926d993257df8c0994e6299d810697488f5e90aa30999385f00d`), `native_fields`, `native_stack_inputs`, `native_elf`, `native_elf_split`, and `native_stride` passed. The two LAPACK replies each went from 350 to 441 JSON bytes including LF: the single new physical row was inserted while all six existing rows and pagination remained. An independently selected BLAS `cblas_dgemm` `--fields=d0c0` stayed byte-identical (68 bytes): its physically readable stack slots sit behind a frame adjustment and are outside the proof. Tested BLAS SHA-256: `2b3fdbf8e9daa85ce62e449b9738cad4c8b50ba220342f51501c9ade19670895`.

The two-commit candidate built directly from the a120792 tree with the same GCC 14 adjustment and passed all 52 selected CPU tests. This local run excludes `standalone`, `gpu_decode_unit`, and `analysis_gpu_on`, and is not hosted CI. All six frozen replies matched the respective isolated candidates. Combined CLI SHA-256: `888a5f6321dee4c045fd827add12cf1f4b9833a858d198d856f92cd7e64344b3`.

Focused end-to-end timings use the same host and options, randomized paired order, 12 fresh CLI processes per side with fresh DFA cache, and six sessions per side with 30 repeated responses per session. OpenJPEG Explain cold median was 2.51→2.24 ms, sample P95 3.89→4.65 ms, first-session median 2.24→2.09 ms, and warm P95 0.056→0.064 ms. LAPACK Fields cold median was 3.15→3.02 ms, sample P95 3.89→3.83 ms, first-session median 3.10→3.12 ms, and warm P95 0.065→0.066 ms. This small CPU-only check does not establish a latency change; the filesystem cache was not controlled and memory and token counts were not measured.
