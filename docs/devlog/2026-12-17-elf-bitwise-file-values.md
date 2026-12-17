# Preserve the original file bits used by vector logic

The first answer already showed the bitwise operations in GNU Fortran's two SIGN helpers, but it gave only the address of the word they consume. An ordinary `explain` now displays the exact 32-bit or 64-bit mask at that same file read. The reader can determine which bits are selected without a separate file-data query. The mask is shown as bits, not as a floating-point value, and no instruction is replaced.

The existing same-block pass retains the original read through a verified whole-register copy. Before attaching a value, it must find a decoded logical operation that reads the entire original word. Partial writes, other lane transfers, unknown instructions, and control-flow boundaries do not prove this. The existing ELF mapping and relocation checks remain the gate; this adds neither 128-bit reads nor new loader cases. Typed scalar loads and comparison annotations keep their previous rules.

## Validation

A: #14's second commit `7b9981d9a724449ee8095253627ca81658d12c48`. B: this change alone. Both were Release GCC 14.2 builds with the same isolated build-only compatibility edit (omitting the brace initializer on the handler array in `native_exception.hpp`). This is not an unmodified or cross-platform build comparison. Target: `libgfortran.so.5.0.0`, ELF SHA-256 `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127`.

| Ordinary first answer | Original physical read | Exact file bits | JSON bytes, incl. LF |
| --- | --- | --- | ---: |
| `+2b9f60` | m32 at `+2b9f64`, `image+0x2d3a30` | `0x80000000` | 216 → 243 |
| `+2b9f90` | m64 at `+2b9f94`, `image+0x2d3a40` | `0x8000000000000000` | 220 → 255 |

Each candidate ordinary answer was complete. Removing its one new `/* file bits … */` annotation restores the previous JSON byte-for-byte, including the remaining dataflow, anchors, scope and return. The inspected library was never executed. These counts are not timing or token measurements.

`native_elf`, `native_elf_exits`, and `native_callsite` passed (three selected tests, zero failures or skips). The ELF regression uses real decoded m32/m64 widths and covers the original RVA, warm responses, compact mode, raw assembly, and decompile. It rejects relocated bytes, a non-identity high-lane transfer, a register overwrite, a low32 overwrite of an m64 witness, a self-zeroing XOR, and a control-flow boundary.

## Reproduce

Build the two source revisions separately with the same compiler and any needed identical local compatibility edit, for example with `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release` and `cmake --build build --target dfa`. Use CTest 3.21+ for JUnit and a Python installation detected at configure time. With `A` and `B` the build directories and `ELF` the file above:

```sh
ctest --test-dir "$B" -R '^native_(elf|elf_exits|callsite)$' \
  --no-tests=error --output-on-failure --output-junit directed.xml
for rva in 2b9f60 2b9f90; do
  for build in "$A" "$B"; do
    env LC_ALL=C DFA_CACHE=/dev/null XDG_CACHE_HOME=/dev/null DEBUGINFOD_URLS= \
      "$build/dfa" "$ELF" --explain="$rva" --gpu=off --json
  done
done
```

Reverting only this bit-evidence commit leaves the earlier floating load and comparison evidence intact.
