# Keep both Win64 stack reads across decoded NOP variants

Base: main `6e636e4b00a4de966bac34dcc3ac09344ebbcdaa` with the original #13 `ec5efcd9c63ac3f36c6b05611ee59f5298590bd2` trial-merged. User review reproduced loss of the first physical read on `66 90` and `0f 1f 00`; one-byte NOPs worked. The fixed-stack proof previously applied its general data/address checks to the prefixes or apparent address operand of a decoded NOP. An effect-free decoded NOP advances the existing straight-line proof without adding a memory event. Other instruction classes and all stack, width and alias checks stay in place.

The fixture in `tests/native_leaf_slots.py` uses the same function with no NOP, `90`, `90 90`, `66 90`, and `0f 1f 00`. It checks original physical RVAs and widths, ordinary/compact output, and explicit declaration as well as inference. For equal-length `90 90` and `66 90`, both physical reads remain at +0x1010 and +0x101f. Genuine ADD, a low-byte read/write, two stack/alias-write cases, and a third read remain represented or conservatively fall back, not treated as no-ops. These are static generated PE fixtures, not a production coverage estimate.

Reproduce with a fresh Linux Release configure/build followed by:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --target dfa -j2
ctest --test-dir build -R '^(native_stack_inputs|native_returns|native_call_inputs|evidence_views)$' --output-on-failure
```

Cloud GCC 14.2: exact stock main built. Candidate rebuilt the only changed product translation unit with the same Release flags and linked against the other stock objects. The four equivalent Python suite entry points passed. The original #13 executable failed the multibyte NOP check before the change. The Windows compiler was not run here. Remove the decoder-certified NOP early step and the new regression block to roll back this part independently.
