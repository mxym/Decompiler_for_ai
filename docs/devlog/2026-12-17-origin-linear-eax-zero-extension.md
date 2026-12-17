# Straight-line EAX result provenance

A closed direct leaf may clear EAX and then write only AL with SETcc. Previously the exact zero-extension proof was used only when enumerating conditional return routes. Origin on a closed straight-line callee still stopped at the partial AL write, even where the physical EAX source and condition were already available.

For explicit EAX Origin, the existing call-effect walk now keeps the same zero-extension witness on this exact linear call site. Only a full already-proven normal return can consume it. An intervening call, tail transfer, stack adjustment, memory write, conditional accumulator write, or unproved high bits do not qualify. The old conditional-route proof, AL/AX/AH/RAX handling, ordinary Explain and CALL behavior are unchanged. The added evidence applies to the EAX/AL relationship only, not a runtime value, argument ordinal, or a type guess. It extends an existing bounded replay rather than scanning for a new target or path.

## Reproduction

These are CPU static queries; the analyzed ELF is never executed. Input Debian libFLAC.so.14, SHA-256 `b39619be623caffbf2b04e7a2c9cc51b4ef20af8ae0434fb2693b50ebff9090f`.

```sh
printf '%s\n' 'explain 43080' 'origin 430a6,al' 'origin 430a6,eax' 'origin 41aed,al' 'origin 41aed,eax' |
  dfa libFLAC.so.14 --session --json --gpu=off
```

The two direct CALLs +430a1 and +41ae8 target +b650, with different incoming pointer chains. Its +b654 clears EAX, +b656 tests a byte at [RDI+0x18] against mask 7, and +b65a sets AL. Before, EAX Origin showed only the partial AL write; the named leaf’s AL trace preserved both physical inputs. Candidate CLI SHA-256 prefix `5975c0de` gives the existing AL evidence plus the exact EAX zero extension for both sites. Comparison in ordinary and compact sessions kept both original CALL/TEST addresses and both distinct caller paths, as well as existing narrower and wider query answers. Synthetic nonzero-high, high-byte-write and memory-write negatives remained unchanged.

The new registered fixture in `native_origin_slots` uses a synthetic Win64 image with two caller roots for the same read-only leaf and a high-bit negative. The old static CLI failed precisely at the missing EAX evidence; the candidate passed the new fixture including reverse order. The exact Linux candidate passed 52/52 selected CPU tests (including this new fixture) using `ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`. An independently authored five-group static matrix confirmed bit/source isolation including conditional destination writes, writes through an unknown address, later AL overwrite, and the old nested route. WebPMux and mpg123 posted Origin results remain byte-identical. There is no hosted CI, Windows, or GPU result. No additional analyzed program ran.

An interleaved A/A and A/B smoke screen on one CPU used 32 fresh
processes per site/side and 24 repeats per process, without flushing
filesystem caches. Compact first Origin JSON 219→398 and 219→461 bytes;
warm median from 7.1→10.4 µs and 7.1→11.4 µs. Ordinary Explain kept its
JSON and 6.5 µs warm median. These results show a richer explicit answer,
not a latency or token improvement. This commit may be reverted without
changing the earlier per-route EAX proof.
