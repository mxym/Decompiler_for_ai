# Show one immediate stack writer for a split vector read

Origin first tries a whole stack source and can fall back to up to four
dword sources. A single m64 immediate writer may cover two of those lanes.
Previously its physical instruction was printed twice. Track the writer's
path index within that read's fallback, not its formatted text. Distinct
writers, distinct read consumers, and different path arms are not merged.
Register-source and original instruction evidence are unchanged.

Real GNU libquadmath `truncq`: `origin 13df6,xmm0` drops the duplicate
+13dda only inside its +13dd0 arm; it keeps the +13e05 and +13e12 evidence.
`origin 13e7b,xmm0` drops only the duplicate +13e62. Ordinary and compact
session output changes from 11 to 10 rows (844 to 768 JSON+LF bytes) and
from 7 to 6 rows (501 to 439 bytes), respectively, in both modes. Raw
ASM, ordinary Explain, and the EAX Origin controls are byte-identical.

Linux GCC Release on 6ec5a46, replacing only the candidate object at link.
The portable `native_origin_slots` regression fails on the unmodified
baseline and passes with the candidate. It also checks separate dword
values and distinct qword writers with equal literal bits: each physical
writer appears once and keeps its original address. This is output
deduplication, not additional value recovery or a latency claim. No
analyzed binary was executed.
