# Origin: preserve the source of a low-register rotate

A legacy immediate rotate of a low byte or word changes only that part of the register. A whole-register Origin query now follows a proved, contiguous same-register definition for both the rotated slice and the preserved upper bits. It still shows the real rotate. It neither infers a source return type nor manufactures an upper value.

The narrow path requires an owned, complete Origin view, a register-only ROL/ROR with an immediate and definite write, and a supported full definition of the same register. It uses the existing backwards loop for up to eight more contiguous instructions beyond the old early stop. Untracked writes and discontinuities stop the proof. It does not generalize to CL counts, rotate-through-carry, memory operands, or a missing full definition. The tests include a preserved nonzero upper value and a blocked partial overwrite.

## Reproduction

Use static CPU mode with ELF libexif.so.12 (SHA-256 a54c61c8fad520d31f65392b152dd025218da0f4cac7b1b32fd9f8fc94e025e7):

```sh
printf 'origin 1bdc7,rax\norigin 1bdc7,ax\nexplain 1bda0\n' |
  dfa /path/to/libexif.so.12 --session --json --gpu=off
```

At +1bdc0, MOVZX EAX reads a word and clears the upper bits. At +1bdc3, ROL AX,8 rotates the word without re-defining those upper bits. The whole-RAX query at +1bdc7 adds the actual MOVZX source while retaining the rotate, 154 to 211 JSON bytes. The narrow AX query, ordinary Explain, raw assembly, and warm repeat behavior were unchanged relative to their respective expectations. The candidate passed 3/3 targeted tests. No target code was executed. This is an explicit Origin evidence improvement, not a default-page, signature-recovery, or latency improvement.

The additional independent assembled ELF checks passed: byte ROR with
seven intervening NOPs retained its old input, while XCHG, a join, an
eight-NOP gap beyond the limit, and an intervening call stayed unchanged.
The new positive regression failed on the previous CLI as expected.
Selected Linux CPU suite: **52/52**. Build and tests used the same local
GCC 14 compatibility shim on both sides; it is not included here.
Windows, GPU, standalone packaging, and performance were not tested.

```sh
ctest --test-dir build -R '^(native_origin_(joins|slots)|evidence_views)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```

Candidate CLI SHA-256:
`dc0cdd62dfd9fab00585e9a27d3abdd76c57d794293978a93ca6dfb6ce2e8b54`.
CPU JUnit SHA-256:
`1cd3c2fe6afd809c84eb81b03d4eb781e55a44db3ad58ee99628eecca5037572`.
