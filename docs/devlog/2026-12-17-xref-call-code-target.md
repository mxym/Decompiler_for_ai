# xref call: reject a data target instead of reporting zero callers

Baseline: existing two-option #23 navigation build, SHA256 `7e7c90204a1458114ce39b216847fdba5ff6ed3e8c7c0b92200690aa04fbe323`. The candidate CLI SHA-256 is `b58271e4035968a13b13c195f23e872a91899b321cc1d8c3db369e2985718f1f` on the same local GCC 14 compatibility setup. Only the analysis CLI inspected the files; the analyzed libraries were not executed.

Direct-call queries distinguish exact relative CALL edges from address-taken uses, tail jumps and indirect calls. The old selector honored that distinction in the index but accepted a symbol resolving to a non-executable import slot, reporting a successful, apparently empty set. The selector now requires file-backed executable mapping at the resolved target before opening the call-only index. It still accepts an executable RVA 0, does not decode or resolve a runtime import chain, and leaves unfiltered references unchanged.

Two reproducible examples:

```sh
dfa libogg.so.0 --xref=call:got:ogg_stream_check --json --gpu=off
dfa libogg.so.0 --xref=got:ogg_stream_check --json --gpu=off
dfa libogg.so.0 --xref=call:rva:2220 --json --gpu=off

dfa libpng16.so.16 --xref=call:got:png_save_uint_32 --json --gpu=off
dfa libpng16.so.16 --xref=got:png_save_uint_32 --json --gpu=off
dfa libpng16.so.16 --xref=call:rva:6800 --native-limit=5 --json --gpu=off
```

On the baseline, Ogg's typed data target and numeric GOT address +8fc8 gave success with no callers. Ordinary GOT xref gave the jump at +2220, whose direct physical callers include ten reached E8 sites. The same-named executable local body genuinely returned a successful empty set within the index's partial coverage. In libpng the second step identifies +6800, which has both direct calls and the tail jump at +7a34; the tail jump remains excluded in the call-only mode. The real-file checker pins both ELF hashes and requires typed and numeric GOT aliases to fail with the existing code-address error and leaves ordinary GOT results, call-to-thunk results and Ogg's genuine executable zero unchanged. Coverage remains partial.

The added static ELF regression distinguishes non-executable header RVA 0, ordinary data symbol `currency`, code-segment zero fill at +1080 with no file byte, and executable no-caller +1040. A separate load-mapped image puts real code at RVA 0 and proves an E8 at +10 points to it. The regression checks both session modes and verifies an invalid data request does not discard the valid xref continuation. The earlier baseline controls were confirmed without executing either fixture.

This is validation of an existing navigation mode, not a new prefix, an index coverage change, or dynamic-binding resolution. No latency or new caller-population count is claimed.

Ogg SHA-256: `642a3280273c5ecd8e1ff6c58c9fac3bffc1da41b878c9362473f59174937f77`. PNG SHA-256: `7dd8e62ca2f3b2b3bb642e485b1324b01950aad82eb63bad2c783ac94d80c001`. Both real checks passed. Local CPU suites `native_query`, `evidence_views`, `native_elf`, and `native_export_xref` passed. A valid address need not be the start of a function or an instruction; the new condition uses the established image mapping only. For typed as well as numeric data aliases, the one-shot command returns rc 3 with `call: requires a direct code address` and no JSON result. Existing session error/pagination behavior is preserved. Reverting this follow-on alone restores the old acceptance of non-code addresses without removing either direct navigation selector.
