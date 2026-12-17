# Recover a proved sign-mask argument at a direct call

## Real evidence

On the stripped x86-64 GStreamer library `libgstreamer-1.0.so.0` (SHA-256 `dc33ad7829ba8682f2df0c3bdcaeaa2c6b606aadc39a4c0455fec2960b31fb39`), three ordinary explanation continuations now print the proved fourth physical call value `0` rather than an unresolved right-shift expression:

| Caller entry | CALL | Ordinary page | Signed guard | Last sign projection |
| --- | --- | --- | --- | --- |
| +db6b0 | +db6fa | 3 | +db6bb TEST / +db6bd JLE | +db6f3 SAR |
| +db780 | +db7df | 4 | +db78b TEST / +db78d JLE | +db7db SAR |
| +db860 | +db8be | 4 | +db86b TEST / +db86d JLE | +db8ba SAR |

These are three sites in **one** real library. The direct target is +fbb90 at all three sites. On every path reaching each site, the tested signed ECX is positive. Its unchanged low-32 version is sign-extended into RDX, copied into RCX and shifted by 63. That fixes the full 64-bit value at the instruction that uses it; an ordinary full-register copy in place of the sign extension would not suffice. No source signature, callee result, or inferred return-storage role is added.

For example, page 3 changes `sub_fbb90(rax,rsi,rdx,u64(i64(rcx) >> 63))` to `sub_fbb90(rax,rsi,rdx,0)`. The affected reply is 18 bytes shorter at each real site. All first responses, other continuations, raw instruction replies, Origin evidence, scope and pagination remained identical in the two session modes, both Explain-first and asm-primed. No first-page or throughput claim.

## Proof boundary

The original literal proof uses 16 definition steps and a separate 32-probe allowance. The private measurement (with byte-identical stdout) showed that the physically selected four-input call advice was already running the literal proof. Each of these three RCX requests exhausted the original 16 steps before reaching the guard, with 27, 31 and 31 probe credits remaining. The new fallback continues from that exhausted cursor once for an exact owned SysV ELF direct-call sign-replication demand. It spends up to 12 of the existing remaining probe credits on already available operands. It does not redo the legacy walk, introduce extra decoding, or use speculative incoming edges. An alternate entry, a write to the requested register, an opaque instruction, an unknown edge or a taken edge into the covered suffix stops the fallback. In particular, TEST of a register against itself is equivalent to CMP that same lane against zero for SF/ZF and the clear OF used by signed conditions, but a masked TEST is not. Neither smaller guarded aliases nor arithmetic shifts retaining a second unknown source bit justify the same literal.

## Reproduction

Run the DFA CPU CLI with the library above, `--session --json --gpu=off` and then `--session-compact --json --gpu=off`. In fresh sessions, ask `explain db6b0`, `next` twice, `function-asm db6b0 96`, `origin db6fa,rcx` and repeat Explain. Repeat with raw first. The corresponding entries +db780/+db860 need one more `next`. Original comparison, copy and shift remain in assembly. The targets and generated fixtures are never executed.

Linux CPU A `40e48c3c68c5428ac3c95292953b76e979067b7ce868ba28a6f397a0287a5ec7`, B `7a56c1c5ce73f06495de83d5912c872ab346e6f62bffc888784c006092d62b35`: all 12 real sessions pass the strict A/B condition above. Independent GCC 14 stripped linked variants passed 24 streams: guarded `-O2` and `-Os` recover only the fourth value (8 streams); guarded `-O1` deliberately remains unchanged (4 streams, the copy is beyond the definition budget); sign-admitting siblings are identical (12 streams).

The portable `native_callsite` regression uses generated ELF data with both finite FDEs fully mapped and a clean-room arithmetic helper. The old executable fails the positive assertion. The candidate passes 18 cases in two modes and two orderings (72 streams, 20 narrowly changed and 52 negative/control streams identical), including two admitted GCC caller shapes, signed W32/W64 writes, cached late proof, sign-admitting or alternate predecessors, distinct registers, narrow and partial writes, and a guard beyond the bounded cached continuation. It needs neither an installed third-party library nor a compiler at test runtime.

The exact combined Linux CPU Release suite passed 52/52 after registration; JUnit SHA-256 `d5009fecb89f9736a041e0677dbf0f7164b3d4f50253645149caa569a9530980`. Run `ctest --test-dir build -R '^native_callsite$' --output-on-failure` to reproduce the portable cases. Revert the argument-proof change and its test together if needed.
