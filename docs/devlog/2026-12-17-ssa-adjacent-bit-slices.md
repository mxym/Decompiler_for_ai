# Rejoin adjacent bits of one proved SSA value

## Before and after

The stripped Imath `nrand48` (+0xabb0, `libImath-3_1.so.29`, SHA256 `dcf5400ee224af08e57cf2098476ab3c84db66512307343b22e2c087b0b9bea5`) used two shifted fragments of the same 64-bit state update to build its return value. Ordinary Explain displayed the correct result, but as an OR of two expanded fragments and an extra temporary. SSA now renders one shift by 17 and the mask `0x7fffffff`. The first receipt is 410 → 351 bytes (including LF) in both session modes, with the original three 16-bit reads and the same ordered 32-bit and 16-bit stores. This is a shorter equivalent answer rather than a newly recovered return.

## Proof and limits

Each OR operand must be a zero-filled projection of one exact paid SSA value. At most eight nodes per arm are inspected, across casts that only truncate or zero-extend, constant logical shifts, and a contiguous constant mask. Destination ranges must be disjoint, adjacent, start at zero, and carry adjacent source bits from the same SSA version. Unknown nodes, including arithmetic shifts, remain opaque. Different reads of the same address cannot alias by textual similarity. No CFG, load or store effects are changed. The proof is disabled for cyclic or typed/project paths. Independent bit-map validation checked 200,000 deterministic random maps plus width boundaries against per-bit identities; it tests the rewrite identity, not the compiled program.

## Reproduce

Send `explain abb0`, `function-asm abb0 64`, `explain ac40` to `dfa LIB --session --json --gpu=off`, then repeat with `--session-compact`. Raw and the separate Imath float query are byte-identical. The analogous glibc `nrand48_r` +0x43f20 is byte-identical as a negative control: its two physical reads occur after a call and are not a single definition. Registered fixtures cover swapped arms, full-width boundaries, gaps, overlap, nonadjacent source ranges, conflicting versions and arithmetic shifts.

Linux GCC14 Release, same build-only compatibility shim for both binaries, no GPU or Windows measurement and no query-speed claim. `ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure` passed 52/52 with no skips. JUnit SHA256 `0b9f32129c1bf5c8cb6bf43a2d7ab7e28306725449f940323a1b0ab17bdacb98`. No analyzed target was executed. This commit can be reverted separately from Fields changes.
