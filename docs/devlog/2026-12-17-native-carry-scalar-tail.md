# Keep the carry-derived return value explicit

An x86 self-SBB produces either zero or the all-ones bit pattern at its actual width. On the selected ordinary output path, DFA now tracks those two bit patterns through at most two already selected register-only operations. If the two results are precisely +1 and −1, it displays the physical assignment as `eax=(CF ? 1 : u32(-1))` or the inverse. A 32-bit EAX write still clears RAX's upper half. A signed jump and the unsigned carry flag are not interchangeable.

The original compare remains visible. Qhull's CMP reads four bytes only once; the following Jcc still guards the result, and the expression does not repeat the memory read. The pass does not move effects across a branch. Alternate entry, observed flags, unrelated source versions and partial writes keep the old representation. Raw assembly and detailed decompilation are unaffected.

## Reproduce

Run `dfa LIB --session --gpu=off` and `--session-compact`; send `explain ENTRY`, `explain ENTRY 50`, `function-asm ENTRY 50` and `decompile ENTRY 50`.

- GNU GMP `__gmpn_cmp +3e400` (ELF SHA-256 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2`): +3e440 retains the physical compare of the two loaded limbs and +3e443..+3e448 becomes one EAX assignment. The equality path still continues the loop. Complete first JSON including LF: 301 → 265 bytes normal and 289 → 253 compact.
- Qhull `qh_compare_anglemerge +1bb00` and `qh_compare_facetmerge +1bb40` (ELF SHA-256 `08f4bb2c9388d18bda3c3696464869c3b2ef9a897d098e62a51305840d0608c6`): original m32 reads at +1bb0d/+1bb4d and original ZF branch stay in place; the equality-side FP work is unchanged. Normal/compact first JSON: 260 → 266 / 258 → 264 and 254 → 256 / 248 → 250. Each first page spends the free row on the following arm, still with cursor 12. Each extended reply is 6 bytes smaller. Neither site is claimed to require fewer queries.
- All six paired raw and detailed frames are byte-identical. Candidate CLI `40e48c3c68c5428ac3c95292953b76e979067b7ce868ba28a6f397a0287a5ec7`, paired on the `4e3d82e8` source with the same isolated GCC 14 compatibility adjustment, not an exact stock-main build.

`ctest --test-dir BUILD -R '^native_elf$' --output-on-failure` runs the portable static regression. The added test function passed 18 normal/compact cases on the candidate, with the prior reference red at the first unsigned-memory positive. The test checks both AND/SUB and NOT/OR, a one-update inverse, a full RAX observation after EAX, the original m32 compare and ZF, and negatives for partial writes, later CF consumption, alternate entry, another source register, and a signed branch. None of the analyzed targets is executed.

No throughput, token count, or generalized compare recovery claim. Revert the carry-tail source and its test together.

Exact combined Linux CPU Release passed 52/52 selected tests after registration. JUnit SHA-256 `96a9afbb2ee3990fe44c451f7b4114f07c7514236c44dca1c9455843a6e97b4b`.
