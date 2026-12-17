# Keep narrow load interpretations when observed fields overlap

## What changed

Keep the existing site evidence for a direct byte or word load that is sign- or zero-extended, even when another access overlaps those bytes. The new detail is confined to the local, untyped ELF SysV Fields view. It prints the original load RVA so the extension belongs to that use, not to the storage. It does not turn an ambiguous field into a declared type, bind a new object, or alter the reads or writes. The existing overlapping m32, floating-point and mask behavior is unchanged. Named, nested, joined and forwarded storage retain the old behavior.

The overlap flag still matters. A write between two reads of the same 16 bits can give them different values, and a signed read and an unsigned read can interpret equal bits differently. The fixture has a signed read at `+0x1033`, a write at `+0x1037`, and a zero-extending read at `+0x103b`. It keeps all three physical sites, without equating the two values.

## Real comparison

Use stripped x86-64 `libpixman-1.so.0.44.0`, SHA-256 `806ef6cd6ff8dace4332b8d611afe2f1c5ec0c1b743ea7ed0ebd48ed307618cd`, build ID `7ecd4a86a7e26bfbe1680a337a2cff9467691f45`. The check uses the same ELF without a Project or debug information.

- `pixman_region_contains_point` at `+0x59dc0`: existing read16 overlap rows gain the exact sign-extension to ECX32 at `+0x59de8`, `+0x59df5`, `+0x59e01`, and `+0x59e0d`. The alternative m64 read at `+0x59ecd` stays a distinct overlapping read64. The nine rows and their order are unchanged. One `fields` session reply grows from 651 to 767 bytes including LF; the repeat is identical. The default Explain and default Function Assembly replies are byte-identical.
- `pixman_region32_contains_point` at `+0x5e5e0`: the same geometry has actual m32 comparisons and a separate m128 read. Its 656-byte Fields session reply, Explain and Function Assembly are byte-identical. Neither function acquires a recovered source type or a new branch assumption.

This puts the width interpretation in the Fields answer that already locates the read. It is not a numerical correction, an Explain navigation improvement, a token reduction, or a benchmark.

## Reproduce and verify

The baseline contains the entry-indexed Fields change. Both CLIs used the same GCC 14 build compatibility shim and CPU environment; this is not an unmodified-main build result. No analyzed binary was executed.

```sh
sha256sum "$PIXMAN"
for cli in "$BASELINE" "$CANDIDATE"; do
  printf '%s\n' 'fields 59dc0' 'fields 5e5e0' 'fields 59dc0' |
    "$cli" "$PIXMAN" --gpu=off --session
  for pc in 59dc0 5e5e0; do
    "$cli" "$PIXMAN" --gpu=off --explain="$pc"
    "$cli" "$PIXMAN" --gpu=off --function-asm="$pc"
  done
done
ctest --test-dir "$CANDIDATE_BUILD" -R '^native_fields$' \
  --no-tests=error --output-on-failure --output-junit overlap.xml
ctest --test-dir "$CANDIDATE_BUILD" -E '^(gpu_decode_unit|analysis_gpu_on|standalone)$' \
  --no-tests=error --output-on-failure --output-junit cpu-selected.xml
```

The registered Fields test passed. The selected CPU suite then passed 52 of 55 registered tests, with zero failures or skips among the selected tests; the GPU and standalone tests were excluded. Candidate CLI SHA-256: `87e48b0c58beeeff5f54fe8468f0abf028f998828467f07327439556629e17c3`; CPU JUnit: `ef2b758545a90a63f40efdb994b7841622cdab795db463b5590be945661528b4`. Six independent control groups passed. Registered fixtures cover conflicting signed/unsigned uses separated by a write, mixed object origins, a register-only extension, and unchanged m32/FP/mask and non-overlap results. Both previously verified FluidSynth Fields replies remained exact. CTest timing is not query latency.

An additional interleaved A/A and A/B smoke screen pinned to one logical
CPU used 32 fresh children with 24 repeat queries each, without flushing
file caches. Compact region16 Fields JSON grew 516→632 bytes; cold
p50/p95 was 1.95/2.58→1.92/2.32 ms and warm p50/p95
6.2/15.7→6.3/16.1 µs. The ordinary control stayed 225 bytes and
region32 Fields 521 bytes in compact mode. The small latency differences
are not a speed claim; no tokenizer was run. Revert this commit alone to
hide the new site evidence without undoing entry-indexed Fields.
