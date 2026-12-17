# Trace conditional scalar float sources at a direct call

## Failure and fix

At two sites in the same stripped zimg Linux x86-64 binary, explicit
Origin named the direct CALL but could not trace which instructions
defined the requested low 32 bits of XMM0. Now, when the nearby original
E8 has a unique owner and the local callee's short normal routes all close,
Origin reports each physical writer and its guard decisions. The original
m32 read is shown at the load, not converted to a constant, and confirmed
self-zero writes remain distinct from the read. No input values, caller
path, function signature, or runtime result are presumed.

The explicit fallback keeps a shared 64-visit limit, at most four paths,
and a 96-byte callee extent. Existing branch flag checks use the already
bounded path prefixes. No budget changes for default Explain or Calls.
Unknown and alternate entries, a missing writer, other widths, store,
nested call, backedge, or non-normal exits remain unproved. Raw assembly
and unrelated query modes are unchanged.

## Verification

- Compared the existing draft at b616439f against this change. On zimg
  SHA-256 7dc2573d9394347949132ccc3826a8ab7ff0bb534b52ad329c5764979f04f0fb,
  open a JSON session in normal or compact mode and run
  `origin 19f57,xmm0.f32` and `origin 19f66,xmm0.f32`. The original E8
  anchors are +19f49 and +19f61; the callee +18310 has two guards and
  three paths ending in the +18345 MOVSS m32 read or +18350 PXOR zero.
  The earlier procedure used Origin, then `explain 18310` and `next`.
  At each site the task takes one query instead of three. Total JSON
  bytes including newlines rise from 576 (normal) or 553 (compact) to
  634, because the guarded writer evidence is now included. No token
  count, latency or second real-project improvement was measured.
- The same binary supplies a double-precision wrong-width contrast.
  Independent GNU assembler fixtures exercise accepted normal routes and
  unchanged missing-writer, store, nested-call, loop, width and
  alternate-predecessor cases. Normal and compact match expectations,
  including repeated real queries in warm/reverse order.
- Portable generated ELF regression is part of `native_elf_split`.
  After a Release build, run
  `ctest --test-dir build --output-on-failure -R '^native_elf_split$'`.
  On Linux x86-64 CPU-only Release, the broader
  `ctest --test-dir build --output-on-failure -E 'standalone|gpu_decode_unit|analysis_gpu_on'`
  gate passed 52/52. Tested DFA SHA-256
  7cc379963c524276fb192e6bf94aec7c40282ff41f587fddbeb57754c35592a0;
  JUnit bdc391b685a985fc8c635c15c4b0408bac7ae097fc07126b0043a2d10c619fa0.
  Inspected binaries were never executed. No new platform or GPU claim.

Revert this change to remove the fallback and its fixture without
affecting earlier evidence changes in the draft.
