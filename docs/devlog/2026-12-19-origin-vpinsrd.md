# Follow original dword sources through register VPINSRD

Reconstructed after loss of the original private worktree. Candidate
is restricted to explicit SysV ELF Origin for register-only VEX.128.
The selected dword comes from the original GPR32 (`imm8 & 3`); the
other dwords follow the pre-write vector source, including aliases.
Memory and legacy forms retain their conservative fallback.

Previous standalone exact 2fe3053 Linux A/B: in zimg +53b3b, low32
follows +53b2e and excludes +53b21; low64 includes both. In OpenCV
+2dd188, low32 follows +2dd184 and excludes +2dd17a; low64 includes
both. Normal/compact raw assembly was unchanged. The registered
evidence-views test failed on baseline and passed on the candidate.
The independent masked lane3 holdout on 49a0689 matched the physical
m128 read and left the memory-insert case byte-identical.

The reconstructed change passed exact c600f0f, f8a954d, and 1017342
GNU/Linux static replays. On 1017342, Release stock and the combined
candidate each passed 53 CTests with two GPU skips. Real normal and
compact origins returned the expected bit sources; raw and the independent
memory insert control stayed byte-exact. No Windows measurement, runtime
sample execution, or speed claim.

Retested on 46a12c5: stock and combined GNU/Linux Release
each passed 53 CTests (two GPU skips), and the updated test failed as
expected on stock. The matching real-program A/B retained the result above.
