# Preserve signed indexed reads on a paid entry arm

ALSA's two interval-query helpers perform real `m32` loads through a signed index on the low arm of their first branch. Fields was missing that read in each function, even though assembly already showed both instructions. This change adds only a Fields observation at each decoded load; it does not change the normal Explain view or infer named members, array bounds, or a source-language type.

## Evidence and bounds

The existing bounded Fields pass already schedules and merges the local edges. A successor of the entry block's first conditional can establish an observation only when that pass proves one actual incoming edge: a complete single explicit predecessor, or the unique physical fall-through. The chosen owner must be an exact untyped ELF function range. No call, indirect transfer, remote entry, true cycle, or ambiguous input path can supply this proof.

The arm starts with only integral full-register entry values already retained by the existing pass, at their current registers. A sign-extended index must be formed inside that arm. Earlier scaled indices, values reloaded through memory or a write, zero-extended indices, reused roots after a divergent merge, and unknown effects do not qualify. At each access, the original decoded direction, width, and address still govern. The observation neither creates a Pointer root nor influences field propagation. Existing lines win at their original physical sites, and the existing limit of 16 independent address observations is unchanged.

## Real checks

Static input: the stripped x86-64 `libasound.so.2` ELF with build ID `7d9fb25225ad788d6d9bbdc2dda84a71b61462b1` and SHA-256 `0faa79c7a37189b9efcd9bff5874cd1af1c05b0cc66831733087d84cbe87e811`. No debug or Project declaration was supplied. The two entries are in the same library, not two independent builds.

| Function and range | Actual signed extension and load | Fields stdout (including LF) |
| --- | --- | --- |
| `+6ea50`, FDE `[+6ea50,+6eb2f)` | taken `JLE`; `MOVSXD` at `+6eac0`, `m32` read at `+6eacd` | 395 → 479 bytes |
| `+6eb30`, FDE `[+6eb30,+6ec61)` | fall-through from `JG`; `MOVSXD` at `+6eb44`, `m32` read at `+6eb51` | 395 → 479 bytes |

Each new line is `entry.rdi[32*i64(i32(entry.rsi))]+0x4 read32`, representing the address for that original read when its arm executes. The other arm actually changes ESI by subtracting 8 and does not inherit this relation. Every old Fields line survived; normal Explain and full assembly remained byte-identical for both entries. The new answers matched the two preregistered JSON frames, including their original scope and old rows. The previous FluidSynth indexed accesses and Pixman overlapping-load evidence also stayed byte-identical. No runtime behavior, latency, or token reduction is claimed.

## Reproduce

Use the same Linux GCC 14 compatibility shim for otherwise equivalent baseline and candidate builds. Given the CLI and ELF at absolute paths:

```sh
printf '%s\n' 'fields 6ea50' 'fields 6eb30' | "$CLI" "$LIB" --gpu=off --session
printf '%s\n' 'explain 6ea50' 'function-asm 6ea50 80' 'explain 6eb30' \
  'function-asm 6eb30 108' | "$CLI" "$LIB" --gpu=off --session
ctest --test-dir BUILD -R '^native_(fields|stride|stack_inputs)$' \
  --output-on-failure --no-tests=error
ctest --test-dir BUILD -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit selected.xml
```

The new native_fields fixtures cover taken and fall-through predecessors, a backward jump to a shared return without a loop, and rejection of a merge with a different root, a pre-existing index, a memory write, zero extension and a memory read before the first branch. They verify actual read sites with assembly and address references; repeat observations agree with the cold view. No fixture or analyzed binary is executed.

Linux compatibility build candidate CLI SHA-256 `69a1319ab9a77c0db68c7ae5ac457cfde3859a7f3a9eb3b4fd5353ef4c9bee67`: 3/3 targeted tests (JUnit SHA-256 `1961fe1ed53cc767691574f07a9f645df2dd3c6bffd89d64a0cf024029ed3e90`) and 52/52 selected CPU tests from 55 registered (JUnit SHA-256 `59386090ad6c4ea07cb3d848cef07294ac9c2d2918b80803e9d3825d890887a5`). The three excluded tests are not covered; this is not a claim about GPU or other platforms. An independently prepared case set was checked in both query orders without a changed result. The patch is a standalone Fields analysis and its registration tests; revert that commit to restore earlier behavior.

The independent four-group branch/index matrix kept Fields, Explain and
original versions identical across modes and query orders, including an
opaque join and a changed pointer root. A CPU-pinned interleaved A/A and
A/B screen used 32 fresh processes per case/side, 24 repeats per process,
and did not flush filesystem caches. Compact first Fields JSON grew
320→389 bytes at both real sites; warm median 5.8→5.9 µs at both,
with noisy cold latency and an unchanged ordinary Explain control.
This is greater evidence coverage, not a latency or token claim.
