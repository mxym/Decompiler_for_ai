# Preserve one proved Origin return arm when the opposite arm is open

This change follows the OpenJPEG provenance change in the same PR. The final pilot is restricted to SysV ELF. It changes only explicit GPR Origin at the nearest physical CALL, for EAX. Explain, call effects, ordinary call sites, ABI layout, caching and the number of route or decoder requests are unchanged. Applicability depends on the first route already meeting the complete old per-route gate. Its one decoded guard must match the rejected route's only guard with opposite direction. A directly identified out-of-body near jump or the existing stack/memory write barrier may stop the opposite route. No proof is borrowed from the instructions after that stop. Decode uncertainty, overlap, missing flags, unsupported branch, nested CALL and limit exhaustion do not produce partial evidence.

On a match the original unresolved CALL row and scope remain. Only the original typed proof for the returning route is appended. The scope states other paths are not proved to return. This is a conditional physical result, not a complete result set, function signature, ABI change, or runtime observation. The other arm may return or fail to return; neither is asserted. The flag and data evidence keep the original instruction anchors.

## Reproduction and evidence

Use the frozen Debian libpng16.so.16 and libcairo.so.2 pinned by the checker. The previously completed passive diagnostic `6944a2559566e7176794da11f187918c43f08041ddd451a0ebc8a5c9ff12f527` left ordinary output unchanged, and established the following outcomes in the actual old paid route walk:

| Origin | Completed arm: branch → result writer | Opposite route stop |
| --- | --- | --- |
| PNG `origin a149,eax` | +9e7d fall-through → +9e7f MOV EAX, EDI | +9e8c stack change |
| Cairo `origin 2be4d,eax` | +6c989 fall-through → +6c98b XOR EAX, EAX | +6c994 out-of-body tail |
| Cairo `origin c0ed2,eax` | same physical callee proof, separate original caller | +6c994 out-of-body tail |

PNG `origin 9f6a,al` failed the first arm in the original probe; it must remain unchanged. The PNG guard is defined by machine-width comparison, not an assumption that the caller's input is an eight-bit channel. Cairo's first memory comparison and callee call anchor remain evidence, not a pointer validity or mutability claim.

Compare the unchanged #24 DFA binary against the same toolchain candidate build. Send the Origin commands to `dfa ELF --session --json --gpu=off` and independently to `--session-compact`. The isolated A/B checker also tested whole-range default Explain and synthetic complete, late nested call, first failure, and post-call AL overwrite controls. No analyzed ELF is executed. The v1 comparison on the three real sites and narrower negative controls passed. The hardened v2 additionally requires a contiguous CALL inside the same Flow block as the query point, excluding alternate direct, switch, or internal-call entries into the use. V2 real A/B passed, but the existing Win64 call-source control rejected its broader admission. V3 leaves PE/Win64 output unchanged, without modifying that test. The v3 executable was `c93a19f2257a0135f5407d473abfd54f74086a015b1d6bedf20bd4cfa4896d0d`. Focused CTest passed 4/4 (`evidence_views`, `native_elf_split`, `native_origin_slots`, `native_origin_joins`; JUnit `26a72824b5298a0206b01271cc31faeac01a1805b9a3ad5c7704d3d57393f193`), including the registered ELF positive, first-failure, complete and alternate-entry controls. The selected CPU suite passed 52/52 (JUnit `cd9d52936ff6041a0c8748fbebe7079da77f4fb6475c7aa7052ab6f0fc0eb0a1`). The same v2 real/negative checker also passed on v3 in ordinary and compact sessions. Ordinary wire bytes including LF: PNG 157→417, Cairo 167→363 at each of its two sites. The old call row remains byte-for-byte in each result. The comparison verifies the opt-in query and explicit unresolved alternative, not argument recovery, runtime reachability, or general closed-result coverage. Timing was not measured. No performance or general recovery-rate claim.

Rollback: revert the isolated explicit-Origin patch; none of the persisted data, formats, or call-analysis state require migration.

Frozen SHA-256 inputs: libpng16.so.16
`7dd8e62ca2f3b2b3bb642e485b1324b01950aad82eb63bad2c783ac94d80c001`,
libcairo.so.2
`55e6961d9c35923426aca75b85e10d69977428ffb6569719be13a87eb4fcab66`.
Both Linux builds used the same uncommitted GCC 14 compatibility shim.
No hosted CI, Windows build, GPU, or standalone packaging result is
claimed. Reproduce the registered regressions after building:

```sh
ctest --test-dir build -R '^(evidence_views|native_elf_split|native_origin_(slots|joins))$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```
