# Report first-pass addresses in a backward limb copy

GMP's backward copy starts from the ends of the two byte ranges and decrements the pointers; the original Fields answer was empty even though its raw code contains the same kind of ordinary 64-bit reads and writes that the forward copy already reports. The new observations describe the actual first batch only, not later iterations or the short remainder. Neither ordinary Explain nor machine code is changed.

## Evidence

In the naturally stripped x86-64 `libgmp.so.10` (SHA-256 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2`), `mpn_copyd` is at `+6a4c0`, exported extent `[+6a4c0,+6a523)`. The symbol extent supplies a boundary, not a type or declaration. The first two LEAs use the full entry RDX for the scale, before the live count is decremented. The `SUB RDX,4; JB` must fall through, corresponding to an unsigned entry count of at least four. Nothing here implies valid pointer bounds or nonoverlap for arbitrary inputs.

The physical first batch has four 64-bit reads at `+6a4d0/+6a4d3/+6a4db/+6a4df` (root entry RSI) and four 64-bit writes at `+6a4e7/+6a4eb/+6a4f3/+6a4f7` (root entry RDI). Both address sequences use `8*entry.rdx` and net displacements −8, −16, −24 and −32 in machine address bits. The output is about the addresses, not about the values written or alias rules. In particular, it neither calls this a memcpy nor combines later accesses into one assumed write.

## Change and controls

Fields already runs a bounded initial pass when a loop's accesses lack a base. It omits proven returns into dominating blocks. The new path only reuses the single adjacent entering edge of the first loop body, optionally across one uniquely reached transit block, using the same decoded register and memory effects. It does not make an iteration invariant or a new pointer origin for another mode. The first draft passed the synthetic direct entry but not this binary: the existing schedule places its +6a4cf alignment instruction in a separate physical block. The final rule consumes ordinary transit effects rather than identifying padding by opcode. A test whose transit computes a different destination deliberately requires different write offsets; a transit with actual implicit stack effects is a negative.

The callers and targets are not executed. Regression controls distinguish an equivalent SHIFT/ADD setup, zero-extension of the count, address-size override, partial destination replacement, memory in the prefix, implicit transit effects, and a genuinely different predecessor. Original fields take precedence and the previous per-pass bound remains unchanged.

## Reproduce

Use equivalent baseline and candidate Linux GCC 14 compatibility builds with the same shim. Set `CLI` and `LIB` to absolute paths.

```sh
printf '%s\n' 'fields 6a4c0' 'fields 6a446' 'function-asm 6a4c0 48' \
  'explain 6a4c0' 'fields 6a4c0' | "$CLI" "$LIB" --gpu=off --session
ctest --test-dir BUILD -R '^native_(fields|stride|stack_inputs)$' \
  --no-tests=error --output-on-failure --output-junit targeted.xml
```

## Results

Baseline CLI SHA-256 `69a1319ab9a77c0db68c7ae5ac457cfde3859a7f3a9eb3b4fd5353ef4c9bee67`; candidate CLI SHA-256 `be275da44da7613ff232626f975e8496902b3045f29db1e3170f986b8847eb77`. The exact two-file candidate diff was 20,090 LF bytes (SHA-256 `61ae4cfdd990d4f84fe8c756373e50388ce1237963c2c7d0e196690738bd3ad6`), with product and test blobs `02033c8072fa16ee26bdcdb9a19682e53529c145` and `e146f0136ef017c5f1d9d81b14260bbab3bf85c7`.

- Reverse Fields added exactly the four reads and four writes: 68 → 781 bytes in normal session JSON, including LF (candidate SHA-256 `cce45ca8db161c93466214125a1eb8f81a20c8895199203351f8056866d7e3fb`), and 68 → 661 bytes in compact JSON. The repeated readback was byte-identical within each session. The 635-byte normal forward Fields stayed byte-identical. Compact's forward response differed only in the reused scope reference (515 → 479 bytes); its evidence was identical. Reverse complete assembly and default Explain were each byte-identical in both modes.
- Three targeted tests passed (0 failed or skipped; JUnit SHA-256 `c850a75abc32e8bfb5f5a06ad85d24fe3a430cf323eb964406d10480e18c214e`). Using a separate query harness, two independent positive variants and five comparison cases retained the expected result in both modes. The full selected Linux CPU set passed 52/52 of 55 registered (0 failed or skipped; JUnit SHA-256 `0b1f29f78927dcc2f15f5839a7f2914c23518c255b0f0dbeb14aa558ecdd263e`). Reproduce the selected set with:
  ```sh
  ctest --test-dir BUILD -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
    --output-on-failure --output-junit selected.xml
  ```

This is a static evidence gain on one real library; the extra rows increase output bytes. It does not establish behavior on GPU or other platforms or measure query performance, time saved, or tokens.

Rollback: revert the first-pass affine-observation commit and its tests together. There is no loader, CFG, mode budget, or file format migration.

Separate local compatibility check: manually reconciled the current draft
scopes with the overlapping Win64 entry-stack tracking kept intact.
The selected Linux CPU suite passed 52/52 and all five real GMP replies
were byte-identical to isolated v2. This is not a GitHub merge or hosted CI.
CPU JUnit SHA-256:
`ea10b5462f29113916ab2eafc6aca0454efc99d185748d8c542c4d25aaf46fde`.
