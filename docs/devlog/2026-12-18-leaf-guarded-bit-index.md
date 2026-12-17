# Complete an ordinary bit-index return only on a proved nonzero arm

BSR does not define its destination at zero. The integer leaf now carries a same-width register fact on the nonzero edge of a physical self-TEST. An alias write, unknown effect or alternate entry drops that fact. A proved register BSR can then contribute its index to the ordinary return; it does not carry forward either the earlier comparison or BSR's undefined flags. The zero edge is evaluated separately. No memory BSR, callable signature, or operand of a different width is inferred.

| Actual ELF entry | Original decisive instructions | Complete first reply | JSON bytes incl. LF (normal / compact) |
| --- | --- | --- | --- |
| GLib `g_bit_storage +a40a0` | TEST RDI,RDI; +a40ac JZ, +a40ae BSR RDI,RDI, +a40b2 LEA EAX,[RDI+1] | `return (arg1 == 0 ? 1 : msb_index64(arg1) + 1)` | 170→162 / 168→162 |
| Vorbis `ov_ilog +18f70` | +18f74 MOV EAX,EDI, TEST EDI,EDI; +18f78 JZ, +18f7a BSR EAX,EDI, +18f7d ADD EAX,1 | `return (u32(arg1) == 0 ? 0 : msb_index32(u32(arg1)) + 1)` | 149→172 / 147→172 |

For either image, use the CPU analyzer with `--session` or `--session-compact` and `--gpu=off`: run `explain ENTRY`, `function-asm ENTRY 64`, `branch JZ_SITE`, then `explain ENTRY` again. The new ordinary replies cover both returns. The old raw disassembly, explicit Branch and equal first/repeated result are unchanged. The raw ASM is still available at its original addresses. Vorbis improves semantics but costs more response bytes. Whole-function evaluation uses its existing fuel, with no new graph or decode pass; no latency claim.

For a nonzero w-bit unsigned bit pattern x, if `2^k <= x < 2^(k+1)`, the machine BSR index is k; adding one gives its bit length. Neither ordinary reply tests signed positivity. GLib's separate zero arm returns 1; Vorbis's separate zero arm returns 0 and its dword operation ignores the input's high 32 bits. A pure integer check used 567 values around width boundaries. The nine ELF controls include non-adjacent independent writes, one original m32 load, mismatched root or width, byte overwrite, an edge that bypasses the proof, a second real memory read, and a live flag consumer. The tracked helper is red on A and green on B; seven independent paired negative fixtures are byte-exact in both modes. Only analyzer commands and the pure integer reference were run; no analyzed program was executed.

Candidate CLI SHA-256 `38c44aaac5501fe9426a88f8fcc84e5c0f72fdeafd65f377fb27542342604b15`; Linux CPU 52/52, zero skipped before test-only registration, JUnit SHA-256 `436ad6e19fab4ac1cac72eb01433114721704da5c96527ad21558b90f0602eb4`.

## Integration with the original-load provenance draft
The exact final combined source and tracked `native_returns` test on the preceding draft after the PEXTRW work passed 52 selected Linux CPU tests; CLI SHA-256 `a35d4ce43b74259be0e62d2606f807c2662e190a790ca782d4fffa271f43e83c`, JUnit SHA-256 `fbd3d1cb359bb27539718a818a0bcab9f01f21492f6d42c76d45fe9acce10465`. Reproduce the targeted regression with `ctest --test-dir build -R '^native_returns$' --output-on-failure`. The four real replies, the nine proof/rejection cases in both modes, and all three independent current PEXTRW Origins in two modes were verified; Windows and GPU were not tested.
