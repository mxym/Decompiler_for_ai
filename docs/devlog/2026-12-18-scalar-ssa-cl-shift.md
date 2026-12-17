# Recover masked CL shifts in scalar SSA

A register shift reads the old CL value even when the instruction writes RCX itself. In the scalar SSA path, SHL/SHR/SAR now accept the architectural 32- and 64-bit register forms with CL, form the effective count using mask 31 or 63, then use the existing typed binary operation. The existing flags state is invalidated. The typed view declines if a later modeled operation would consume those flags; it does not claim that a zero count changes the flags or that overflow is defined for all nonzero counts. No extra body traversal or new loader assumptions.

## A/B reproduction

Use the same library and analyzer CPU invocation (`dfa FILE --gpu=off --session` or `--session-compact`); do not execute the library.

- giflib `libgif.so.7` SHA-256 `6cd3c080a86388318765b6c5d2fda2439f5f7cb537bcd4a463ce297b50b60fcb`: `explain 5ae0` shows the full GifBitSize loop on its first page. The old reply already showed the control flow, but left +5af2 `shl eax,cl` in raw assembly. In V1 the loop condition is a typed signed 32-bit comparison applied to the 32-bit result of `1 << (count & 31)`. The increment and return-9 edge are still present. Standard JSON 242→253 bytes; compact 230→253 bytes; each includes LF. The raw answer and repeated queries were identical in each mode.
- Vorbis `libvorbis.so.0` SHA-256 `0685850ab1d1e71e4c162c18b26bfa41a9dd97ff22682a773df4ba6df3bc961a`: `explain 98f0; next` now shows both +9936 and +9946 SAR64 operations. It uses the earlier ESI value plus one (32-bit wrap) for the first masked count, then the unchanged ESI value for the second. The first result is stored by +9942 as m64; the second arithmetic shift consumes that same result and +9949 stores its low 32 bits as m32. Independent loads and other stores remain in sequence. Complete two-page JSON 481→689 bytes standard and 464→645 compact including LF; raw `function-asm 98f0 64` unchanged in both modes.

## Test scope

V1 CPU CLI SHA-256 `1e0521fe70c01ee3fef7304215c78700111931fec07eae02b68a0d6458d4a49e`, actual CPU suite 52/52, JUnit SHA-256 `a6becdafbddb61d32bc8717c77734f1bac84e5da7c037f22fafb5e0e187e64d2`. Seven independently assembled static controls were also inspected with the same CLI in both modes: OF, CF and ZF observation, m32 memory shift, and a fragment of a routine exceeding the SSA size limit. All kept the original shift and raw location. An independent integer oracle checked 36 cases (SHL/SHR/SAR × 32/64 × counts 0, 1, 31, 32, 63, 64). That oracle verifies the rule, not execution of these binaries.

A second local candidate removes redundant count casts by applying the same narrow hardware mask to the already validated SSA version before converting it to a byte. V2 has passed patch application and source syntax checks; the measurements above are V1 only. No performance or Windows validation claim.

### Final V2 on the current PR base

The same SSA count version now feeds the AND directly: for masks 31 and 63, stripping the earlier redundant low-byte/wide conversions changes no bit. In the two real GIF first responses the final JSON bytes are 242→244 and 230→244. In Vorbis the total for the two affected pages is 481→676 ordinary and 464→632 compact. The original m64 write, m32 write, both distinct physical count versions and raw assembly remain intact. This is a semantic readability gain, not a token reduction. The independent older PROJ tests remained byte-identical in both modes.

The final combined CPU suite with the registered observers passed 52/52; CLI `8ce146160dd18f7d1520a3cd59c1e8428fcd965d63798789e3c2d0c90b389712`, JUnit `39f44a63b295ce6d1834aebb48118b9ee59d7d9921ae15b90c0b65e2600d6d7b`. No non-Linux, GPU, model token, or general runtime claim.
