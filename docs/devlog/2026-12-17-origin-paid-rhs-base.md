# Address provenance beside a direct-call result

Explicit Origin already explained the left side of a subtract whose original instruction read a separate memory operand. In a real instance the right side's physical address still required a second query, even though the original backward walk had already passed its defining instruction.

This change captures one same-site right-hand base observation during that walk. A complete near direct return can carry the observation across the original CALL only if its same paid short-leaf witness proves that physical register untouched. A partial or conditional alias write, second call, opaque transfer, path discontinuity, unsupported writer, unknown predecessor, or exhausted local history ends the observation. The top-level query requires a complete uniquely rooted flow with no alternate indirect entries or tables and emits only a distinct full-width address writer the original trace actually visits. No new decoder call, analysis walk, index, cache, or inferred ABI role was added. Bounded observation, validation and emitted text have unmeasured cost.

## Real reproduction

Debian libopenjp2.so.7 SHA-256 `aa1654c4757c8b37f744d1b12c75f19166b298c05c0c8dbcff5467e300e3da18`. All commands are CPU static queries; the analyzed library is never loaded or executed.

```sh
printf '%s\n' 'origin 19ae7,rax' 'origin 19ae7,rax 4' 'origin 19ae7,rax 4 4' |
  dfa libopenjp2.so.7 --session --json --gpu=off
```

The original four rows describe +19ae4 `sub rax,[rbx]` and the closed +19adf→+9570 result including its original left m64 source. The candidate retains those rows and adds `rhs base: mov rbx, [rdi+0x148]` at +19ad0. It does not report the current value of that memory or claim that RDI still has its value from the writer instruction. With limit 4 the original four rows stay on the first page; the candidate reports `limited=true,next_skip=4` and the explicit skip returns precisely the extra row. Other scope and evidence remain unchanged in ordinary and compact sessions. Measured JSON byte lengths: normal Origin 297→352, compact cold 297→352, compact repeat 283→338; limit-4 first response 297→310 (metadata only) and skip-4 response 62→116 (new physical row). Ordinary Explain and raw output were byte-identical. This is an improvement to explicit physical provenance, not a change to Explain, a signature, or a general argument-recovery claim.

## Verification

Candidate SHA-256 `19fa46573f8f64c27990c2f18fa932a78769535399d3ced652106658a243d738`. Focused CTest: evidence_views, native_elf_split, native_origin_joins and native_origin_slots (4/4, XML SHA-256 `913157d6fa30d1c1ec2da1f9c2de808e31a1e2be070a0433357c6b57eb8c65da`). CPU suite 52/52, XML SHA-256 `f49480f34348f0f2cdad5752835289b70a299dd497920c89f05b09e7b490c171`.

The registered synthetic ELF distinguishes two callers of the same target and guards partial alias and extra-call rejection. Independent static QA exercised two other caller paths separately; it is not another natural application result. The real Cairo control remains unchanged: its old left trace already supplies the base, and the earlier unrelated call cannot become additional evidence. Low limits, unselected queries, distinct call-site sources, truncation and reverse query order were checked. No throughput, latency or broader coverage claim.

Both CLI builds used the same uncommitted GCC 14 compatibility shim on
Linux. Neither Windows nor GPU nor standalone packaging was measured.
After building the CPU targets, run:

```sh
ctest --test-dir build -R '^(native_elf_split|native_origin_(joins|slots)|evidence_views)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```
