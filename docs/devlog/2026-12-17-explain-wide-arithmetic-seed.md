# Retain the arithmetic width after an extending move

When a narrow read or register value is extended and used by a grouped 64-bit ADD/SUB, the old explanatory expression showed the narrow input cast but did not make the intervening widening explicit. For example, `rdx=i32([rax]) + 16` can be read as a signed 32-bit addition. The hardware sign-extends before adding in 64 bits. The new expression `rdx=u64(i32([rax])) + 16` makes the ordering and modulo-2^64 arithmetic visible. It does not prove a source-language type or argument role.

The change is in formatting an already-lifted update. It applies to the first 64-bit ADD/SUB following an extending move, not an unrelated later arithmetic step. No instruction, load, store, branch, flag producer, or callee convention changes. A live OF consumer keeps its separate physical ADD and exact branch.

## Real static checks

Tested with CPU analyzer only; none of the libraries was executed. Compatible baseline CLI SHA-256 `6597e6335970a97e30477b070c73cb4440e62d88404149759894865496c4a991`; candidate `c5c96e509c22f406181140908c13ffe5fc1fbe9b97cae2efb103b0c0b4008241`. CPU suite 52/52 (JUnit SHA-256 `64998f7b353b2dba4a6e11323717c8e1b1ce6757b79791772a3a334e0e5ac274`).

| ELF | Owner RVA / fragment start | Paid machine seed and update | Old → candidate subexpression |
|---|---|---|---|
| MPFR `libmpfr.so.6` | `46d80 / 46f7f` | +46f91 MOVSXD RBP,EAX then +46f94 ADD RBP,1 | `i32(eax) + 1` → `u64(i32(eax)) + 1` |
| FFTW `libfftw3.so.3` | `26a40 / 26aa3` | +26aa3 MOVSXD RDX,m32 then +26aa6 ADD RDX,16 | `i32([rax]) + 16` → `u64(i32([rax])) + 16` |
| Vorbis `libvorbis.so.0` | `15930 / 15a9e` | +15a9e MOVSXD R11,R15D then +15aa1 SUB R11,1 | `i32(r15d) - 1` → `u64(i32(r15d)) - 1` |

The MPFR source is the low EAX bits consumed immediately after physical call +46f8c; the change neither proves nor predicts what the callee returns. FFTW uses the widened RDX for a subsequent scaled address without creating another read of the seed. None of these real cases claims to hit a numeric extreme at runtime.

Use each ELF path under `/lib/x86_64-linux-gnu` and the corresponding RVAs from the table:

```sh
"$dfa" "$elf" --explain="$owner" --from="$from" --json --gpu=off
printf 'explain %s\n' "$owner" | "$dfa" "$elf" --session --gpu=off
```

For the second command, append `next` lines to reach ordinary pages 12, 4 and 10, respectively. The same assembly sources/anchors appeared in ordinary and compact modes. The only changed natural page adds five bytes for the explicit widening; first pages, other visible pages, and raw assembly were unchanged. The explicit fragment comparison showed exactly the same widening. This is not a real first-page recovery or a latency claim.

Input SHA-256: MPFR `4e3ccf5b442fc91054b0153140fe62939009f98ca1367f45de62376d5b18d28c`; FFTW `cd2c5964adadc66703a8c88cd308bf4bf75fc674e6490559482fdbfa182dc6cb`; Vorbis `0685850ab1d1e71e4c162c18b26bfa41a9dd97ff22682a773df4ba6df3bc961a`.

## Controls

A benign static first-page fixture reads an unconstrained 32-bit register and stores the full 64-bit result. For example, at `0x7fffffff`, the physical full-width addition by 16 produces `0x000000008000000f`, not the sign-extension of a wrapped 32-bit sum. The negative end exercises subtraction after sign extension, not a signed 32-bit intermediate. Tests cover signed 16-bit and zero-extended 8-bit seeds, a subsequent mask, a 32-bit-update negative, live OF/branch preservation, and raw/repeated views across both session modes. The fixture was analyzed as bytes, not run. Separately, four independently generated ELF/PE controls (36 entries across six views, 216 outputs) were byte-identical; those controls are non-regression evidence, not additional recoveries.
