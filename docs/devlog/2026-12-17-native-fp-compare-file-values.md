# Attach ELF file evidence to the comparison that reads it

In libsamplerate 0.2.2, the original body already shows both floating-point bounds and their control flow. The previous ELF scalar evidence covers the `MOVSD` lower bound (1/256), but its separate `COMISD` upper bound appears only as an address. For ordinary `explain`, attach the existing file-literal annotation to that comparison, not to an earlier row or the function header.

## Validation

Stock #14 head `a279fa38a55bfb6bf4570c31f1441d43326f6c24` versus this revision, both Release GCC 14.2 with the same isolated build compatibility edit (the `native_exception.hpp` handler array declaration omits its brace initializer; not part of this change). This is a paired GCC14-compatible build, not an unmodified build or a cross-platform result. The inspected ELF was `libsamplerate.so.0.2.2` (SHA-256 `2c6ac93554ae3297ad18e81d377c39d291141e4d40a73e6f7281e49a7fcb033b`). No declaration or debug types were needed.

| Ordinary first answer | Existing physical read | Confirmed JSON bytes, incl. LF |
| --- | --- | ---: |
| `+1870`, ratio predicate | `+1886` reads m64 at `image+0x69f8` | 235 → 250 |
| `+16e0`, ratio setter | `+16fc` reads m64 at `image+0x69f8` | 274 → 289 |

In each case exactly ` /* file 256 */` was added to the original comparison row. Removing it gives the exact old JSON. The original lower-load note, anchors, scope, short-circuit order, setter write, and completion were unchanged. In particular, an ordered-only `<=` is not equivalent to the original negated greater-than when the comparison completes unordered. A null destination or a failed lower-bound check still bypasses the relevant original scalar reads. These are static control-flow checks, not NaN executions or processor-environment claims.

The `native_elf` test first exposed that a folded SETcc had retained its physical comparison RVA but not its typed row identity. The fix retains that identity without turning the text row back into an executable operation. The targeted regression passed with raw RVAs, selected-row paging, unchanged compact/decompile display, and negative controls for a relocated or nonfinite operand, a 32-bit comparison, and a row with two memory comparisons. `native_elf_exits` and `native_callsite` also passed on the same candidate executable in the earlier test invocation. Three distinct tests passed, not the full suite; no latency or token claim.

## Reproduce

Build the previous and candidate source in separate Release directories with the same compiler and, if needed, the same local build-only compatibility edit. Use CTest 3.21+ for JUnit and a Python installation detected at configure time. For example, with `A` and `B` absolute build directories and `ELF` the inspected file above:

```sh
# For each checked-out source dir, configure with -DCMAKE_BUILD_TYPE=Release.
cmake --build "$A" --target dfa
cmake --build "$B" --target dfa
ctest --test-dir "$B" -R '^native_(elf|elf_exits|callsite)$' \
  --no-tests=error --output-on-failure --output-junit directed.xml
for rva in 1870 16e0; do
  for build in "$A" "$B"; do
    env LC_ALL=C DFA_CACHE=/dev/null XDG_CACHE_HOME=/dev/null DEBUGINFOD_URLS= \
      "$build/dfa" "$ELF" --explain="$rva" --gpu=off --json
  done
done
```

The original ELF loader proof still decides whether bytes qualify as file evidence. This change neither widens that proof nor changes a comparison, branch, read width, raw assembly, or pagination rule. It does not add file annotations to compact sessions or decompile.
