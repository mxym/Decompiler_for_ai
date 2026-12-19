# Keep the physical XMM source of a 64-bit spill reload

GNU libquadmath `frexpq` saves XMM0 with one m128 MOVAPS at +4ca0.
Its +4ca4 m64 read consumes bits [64..127]; the +4cb5 m64 read,
on the fall-through path of +4caf, consumes bits [0..63].
On ee7a6c4 both explicit Origin queries reported only the load and
an unresolved stack value.

The prototype makes the existing StackHistory available to a narrow
explicit Origin query after a fixed-frame m64 MOV. Only a proven
full-width vector copy can supply its physical store. Output names
the source register bits **at that store**, not an entry argument,
floating interpretation or whole XMM reload. Partial overlap and
unknown writes still stop the lookup; predecessor joins stay on the
old route. No ordinary Explain or calling-convention logic changed.

Verified on same-tree Linux GCC Release A/B at a28ef8a. In both session
modes, the high/low queries went 128 to 192 and 123 to 185 JSON+LF bytes;
both keep the original load text. Raw ASM, ordinary Explain and the
+4d3f XMM join are byte-identical. Six static PE controls in both modes
cover both halves, an XMM overwrite after the store, an m32 read, a
partial overlap, an unknown alias and a conditional write. The existing
native_origin_slots and native_origin_joins scripts also passed. No
whole-suite, timing or new ABI recovery claim. No target was executed.

A portable regression is registered in `native_origin_slots`, with both
session modes and an independent ASM check of each original load. Run
`ctest --test-dir BUILD -R '^(native_origin_slots|native_origin_joins)$' --output-on-failure`.
The exact a28ef8a baseline fails on the missing store row and the
separately built candidate passes. The earlier 6bd2646 verification
produced the same real-query results.
