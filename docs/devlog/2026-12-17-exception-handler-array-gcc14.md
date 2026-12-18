# GCC 14: default-construct exception handler cache entries

Base: a1207927c76d3f1615370b4176784d6bcc5d1ba4, verified source tree 76358c6e1188f3bac91f10ce4e431f5c0e6b889e. Only `src/core/native_exception.hpp` changes in the product. No #10 or analyzer logic.

GCC 14.2.0 / libstdc++14 C++20 rejects aggregate initialization of the eight pairs via an explicit pair default constructor while processing the enclosing class. The replacement default-initializes the array, which default-constructs each pair. The default pair constructor value-initializes first and second (standard [pairs.pair]; installed libstdc++14 bits/stl_pair.h:346–349). Therefore the uint32_t handler key begins at zero, and Personality's constructor with default arguments gives Language{} (Unknown=0) and gate=0. The index remains next=0; ring lookup and write path are unchanged. A same-type constexpr static assertion with a nested default-argument class independently checked all eight zero fields on GCC 14.

**Actual:** Feeding the exact upstream header to GCC 14.2.0 with -std=c++20 and existing source include directories, -fsyntax-only reported :43 and :37, exit 1. After changing only handlers{} to handlers, the same syntax check exited 0 (both have the expected pragma-once-in-stdin warning). A fresh isolated build of the reconstructed a120 source with exactly this one-line code change succeeded. This is not a pass for unmodified upstream. No sample execution or performance claim.

**Reproduction.** Start from a clean verified Git checkout of a120 (or a verified reconstruction). In a fresh checkout/build directory apply the one-file patch, and verify git diff names only src/core/native_exception.hpp and git hash-object reports 00593a4e0876732345e5e648928482955ae98181. Original blob f8e1c82c7ead44b134a17864ab98a80397e8d984 must be retained at the clean revision. Establish no environment overrides or other fixes. With GNU 14.2 and CMake/CTest 3.31.8 on Debian 13:

```sh
cmake -S "$src" -B "$fresh" -G 'Unix Makefiles' -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_TESTING=ON -DCMAKE_C_COMPILER=/usr/bin/cc -DCMAKE_CXX_COMPILER=/usr/bin/c++ \
  -DPython3_EXECUTABLE=/usr/bin/python3.13
cmake --build "$fresh" --target dfa --parallel 4
mkdir -p "$fresh/noicd"
OCL_ICD_VENDORS="$fresh/noicd" ctest --test-dir "$fresh" --output-on-failure \
  -R '^(native_elf_exits|native_seh|native_throw_flow)$'
```

Confirm the three names are registered and record pass/fail/skip, compiler and CLI SHA rather than infer results. These are ordinary static fixture checks; no analyzed PE/ELF is executed. Do not roll in the unrelated libc++ file-clock/cache-stamp compiler issue. Reverting this one line restores the old build blocker on this compiler.

## Existing byte-identical build: targeted verification

The coordinator confirmed the already-built a120 local header delta is byte-for-byte the formal one-line candidate above. On that exact compatible CLI (SHA-256 dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823), native_elf_exits, native_seh, and native_throw_flow passed 3/3. JUnit SHA-256 9bf161478f477f06b8f0d77a5bd48f2dccd4be578c0e92af0b6e77742abf71f6. This is targeted functional evidence for the byte-identical candidate, not an upstream no-change build or a full suite. The original header fails before tests on this toolchain.
