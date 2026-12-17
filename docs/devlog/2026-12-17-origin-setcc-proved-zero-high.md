# Retain the high-zero writer after a narrow SETcc result

The original explicit Origin at stripped libxxhash `XXH128_isEqual +0x7d95` can now trace the old XOR EAX,EAX at +0x7d87 as well as the existing SETZ AL. This proves RAX can only be 0 or 1; the original flags and the unknown truth value are unchanged. It is not a claim that the comparison is true, or that ordinary Explain now inferred a new signature.

The addition requires a complete, owned single local path, an exact SETcc into AL immediately before the normal RET, an old explicit full zero of the same accumulator, and no intervening partial/full alias write or new entry, within the bounded local history. It retains the actual old instruction and address. AL-only queries, ordinary and raw stay unchanged.

Use both Session modes on libxxhash with `origin 7d95,rax` and `origin 7d95,eax`; `origin 7d95,rax 1` plus `next` reproduces the complete answer. MPFR `origin 52e25,rax` is an actual nonzero-high negative: SETZ does not clear bit 63 there; only a later MOVZX does. All checked MPFR views are unchanged. Registered temporary ELF tests cover AH/AX clobbers, nonzero high bits, skipped initialization, unknown previous state and the history bound. No sampled library was executed, no latency claim.
