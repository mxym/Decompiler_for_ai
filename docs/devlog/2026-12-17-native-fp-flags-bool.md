# Same-compare scalar floating booleans

Ordinary Explain can combine a low-byte SETcc and a register CMOV into
one full scalar Boolean assignment when both use the same physical FP
comparison flags, the destination starts at full zero width, and the
CMOV source is independently proved zero or one. The original floating
comparison, memory operands, seed writes and later instructions stay in
place. Unknown upper bits, a competing writer or entry, and memory CMOV
keep the original output. No branch, exception, or MXCSR behavior is
folded; the raw and detailed views do not change.

## Verification

On the Linux GCC 14 compatibility build, the verified CLI SHA-256 is
`e5432b1427b84eec7db175d0be29ad4c08f9c161617052965e0fea1726c6fba4`.
Eight ordinary/raw/detailed fixture pairs passed in each session mode.
The installed static real-program checks used:

```sh
printf 'explain 4ad90\nfunction-asm 4ad90 24\ndecompile 4ad90 24\n' |
  BUILD/dfa GLIB --session --gpu=off
printf 'explain 258dd0\nfunction-asm 258dd0 24\ndecompile 258dd0 24\n' |
  BUILD/dfa LAPACK --session --gpu=off
# Repeat with --session-compact and the LAPACK +355200 negative.
ctest --test-dir BUILD -R '^native_returns$' --no-tests=error --output-on-failure
```

* GLib `g_double_equal` at +4ad90 now presents `eax=(ZF && !PF)`;
  JSON is 180 → 170 bytes in each mode.
* LAPACK `dlaisnan_` at +258dd0 now presents `eax=(!ZF || PF)`;
  JSON is 180 → 171 bytes in each mode. This is unordered or unequal
  for the two physical operands, not an assumption that they are
  identical. Both results still show the original UCOMISD and two
  separate 64-bit memory reads.
* LAPACK's +355200 negative stays byte-identical (257 ordinary / 255
  compact). The live upper EDX parts are not proved Boolean; the
  original DL use and separate 32-bit comparison remain visible in the
  archived raw/detailed views. Fixture negatives also cover partial
  seeds, competing FLAGS, source-byte overwrites, a memory select and
  an alternate predecessor.

Sizes include the terminal newline. These are scoped output comparisons,
not token, latency, whole-program accuracy or unmodified-main claims.
Target binaries were not executed.

## Exact combined validation

Linux x86-64 CPU Release passed all 52 selected tests on the exact
combined x87-parent source, including the registered `native_returns`
regression. An initial `search_ranges` run could not allocate its test
file on the RAM disk; a complete serial rerun on the same linked binary
passed after freeing generated object files from finished builds.
The linked receipts for the real GLib and LAPACK pairs and the natural
LAPACK negative match the expected byte totals in both modes. Eight
separate fixture pairs per mode also passed, leaving the raw and
detailed views unchanged.

Tested DFA SHA-256:
`7edb19a785ed2e587835a5074f9d76edab5531a29a649137237997924fdd183d`.
Final JUnit SHA-256:
`7673c30a4851ee2686ee08b0e60f212eae1321c5e4dd4824c156e64f053aec44`.
