# Repeat an outline-selected fragment without returning to the entry

An outline row carries fragment intent; on the old CLI, immediately selecting the first row of that returned fragment lost the intent even when its RVA was identical. In MPFR mpfr_mul, the second explain @1 returned the function at +16160 instead of the loop fragment at +164a0. The same issue was confirmed in LAPACK dlarfg (+282b50, fragment +282e70).

The session records only a successful bare outline/fragment Explain selection that starts its returned page at the verified same RVA (no skip or explicit FROM). A subsequent bare explain @1 can retain that intent. No JSON fields, renderer rules, pagination limits, range syntax, asm addresses, explicit FROM, or ordinary body anchors change. Existing first selection of an outline remains unchanged.

GCC14 stock 6e636e4 core/vendored libraries; rebuilt all three CLI translation units and relinked in an isolated directory. A b76e7641… fails the new rich-cycle regression; B 50484f08… passes test_native_outline.py. Both real library streams checked in ordinary and compact: outline→fragment→same fragment, same raw instruction and explicit FROM. No target execution or timing claims.

Nonzero skip on a remembered fragment keeps the existing whole-function row-reference routing; a first selection from the outline still honors the outline fragment. The test compares aliases to explicit numeric destinations, plus Decompile, assembler and explicit FROM controls.

Final V2 Linux combination (CLI SHA 77d8b6b1…): 53 passed, two GPU-only skips, no failures. Windows was not run.
