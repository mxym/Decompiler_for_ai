# Win64 调用实参比较 / Win64 call argument comparison

这些工具比较用户实际能读到的调用目标、实参数量和已知常量所在位置。它们独立于 DFA 的构建和运行。额外依赖为 Python 3.10+、pyelftools、pefile 和 Capstone。如需与商业版或开源反编译器比较，还需要带 Hex-Rays x64 的 IDA 或 Ghidra。

These tools compare visible call targets, argument counts, and the positions of independently known constants. They run independently of the DFA build and CLI. The optional dependencies are Python 3.10+, pyelftools, pefile, and Capstone. To collect a reference result, install IDA with the x64 Hex-Rays decompiler or Ghidra.

## 生成和测量 / Build and measure

以下 PowerShell 命令使用本机 x64 MinGW GCC。示例的源文件来自 TinyXML-2 10.0.0。pugixml 1.14 可用 `src/pugixml.cpp`，Dear ImGui 1.90.9 可用 `imgui.cpp`、`imgui_draw.cpp`、`imgui_tables.cpp` 和 `imgui_widgets.cpp`。保留编译器和 binutils 版本，以及源码提交和构建参数。发布分数时也记录各工具版本。

The PowerShell example uses MinGW x64 GCC and TinyXML-2 10.0.0. For pugixml 1.14 use `src/pugixml.cpp`. For Dear ImGui 1.90.9 include `imgui.cpp`, `imgui_draw.cpp`, `imgui_tables.cpp`, and `imgui_widgets.cpp`. Record the compiler and binutils versions, source revisions, build flags, and decompiler versions. [TinyXML-2](https://github.com/leethomason/tinyxml2/tree/321ea883b7190d4e85cae5512a12e5eaa8f8731f) · [pugixml](https://github.com/zeux/pugixml/tree/db78afc2b7d8f043b4bc6b185635d949ea2ed2a8) · [Dear ImGui](https://github.com/ocornut/imgui/tree/cb16be3a3fc1f9cd146ae24d52b615f8a05fa93d)

```powershell
# From the DFA repository root.
python -m pip install pyelftools==0.32 pefile==2024.8.26 capstone==5.0.6
$bench = 'tools/native_call_benchmark'
$out = 'out/call-benchmark'
New-Item -ItemType Directory -Force "$out/truth"
g++ -O2 -g -gdwarf-5 -std=c++17 -shared '-Wl,--export-all-symbols' path/to/tinyxml2.cpp -o "$out/truth/tinyxml2-g.dll"
objcopy --strip-all "$out/truth/tinyxml2-g.dll" "$out/tinyxml2.dll"
objcopy -O elf64-x86-64 "$out/truth/tinyxml2-g.dll" "$out/truth/tinyxml2.debug"
python "$bench/ground_truth.py" "$out/tinyxml2.dll" "$out/truth/tinyxml2.debug" "$out"
python "$bench/export_dfa_calls.py" path/to/dfa.exe "$out/tinyxml2.dll" "$out/tinyxml2.entries" "$out/tinyxml2.dfa.jsonl"
python "$bench/run_reference.py" ida path/to/idat.exe "$out" "$out/tinyxml2.dll"
python "$bench/run_reference.py" ghidra path/to/analyzeHeadless.bat "$out" "$out/tinyxml2.dll"
python "$bench/score.py" "$out/tinyxml2.truth.json" "$out/tinyxml2.dfa.jsonl" dfa
python "$bench/score.py" "$out/tinyxml2.truth.json" "$out/tinyxml2.ida.jsonl" ida
python "$bench/score.py" "$out/tinyxml2.truth.json" "$out/tinyxml2.ghidra.jsonl" ghidra
python -m unittest discover -s "$bench"
```

`ground_truth.py` 按 PE 导出和 `.pdata` 生成排序后的入口清单，并比较剥离前后同一虚拟地址的全部 `.text` 字节。工具输入是剥离后的 DLL 和从它自身即可生成的入口清单。DWARF 仅在评分阶段核对 E8 指令、调用方、目标声明、参数类型及调用点位置。以独立目录和数据库开始每次引用工具运行。IDA x64 显式选择微软调用约定，Ghidra 使用 x86-64 的 windows compiler spec。

`ground_truth.py` orders the union of PE exports and unwind entries by address. It checks the entire mapped `.text` against the DWARF carrier at the same virtual address. The tools receive the stripped DLL and the entry list that can be regenerated from it. DWARF supplies independent evidence for matching E8 instructions, callers, callee declarations, parameter types, and call-site locations. Start reference runs in fresh directories and databases. Use Microsoft's x64 convention for IDA and the x86-64 windows compiler spec for Ghidra.

如需把普通正文中只显示导出名的 `call` 或有序调用计入，给 `export_dfa_calls.py` 添加 `--unique-export-names`，并输出到单独的新 JSONL。该选项从分析输入 PE 的导出表取精确名称，要求名称和地址均唯一，由分页和机器 E8 重新验证归属。使用同一规则重新提取两个被比较版本。发布修订后的数字时，保留原提取规则和原始结果。

Pass `--unique-export-names` to `export_dfa_calls.py` and save a separate JSONL to attribute calls whose ordinary display identifies a target by export name alone. This option takes exact names from the analyzed PE, requires both the name and its address to be unique, and verifies attribution using the paged body and the machine E8. Apply the same extraction rule to both versions of a comparison. Keep the original extraction rules and results when publishing a revised score.

可选的 `--source-map` 用于核对分支重排后单行显示的调用。导出器在 DFA 提供的行内 RVA 上独立解码，只接受唯一、目标一致的直接调用。源地址缺失的普通行仍按分页定位，多调用行仍检查路径顺序。配合 `--session=compact --unique-export-names` 时，两版都要加上相同选项并分别保存。常规模块计时和历史口径保持不变。

Use `--source-map` to check single calls on reordered rows. The exporter decodes each mapped instruction independently and requires exactly one direct call to the displayed target. Rows lacking a map still use pagination. Expressions with several calls retain the path-order checks. Use the same options for both executables and separate output files. The default module timings and historical extraction mode are unchanged.

同一短路条件可同时包含唯一导出名和带地址的调用。导出器逐项读取，并对照分页边界与 E8 目标。只有各路径调用序列都是同一顺序的前缀时才合并登记。嵌套调用、同名歧义和可跳过前一调用的路径不据此计入。

A short-circuit condition can mix unique export names with calls identified by address. The exporter checks each operand against page boundaries and E8 targets. Each path must execute a prefix of one common call sequence. Nested calls, ambiguous names and paths that skip an earlier call do not qualify.

## 批量比较 / Module benchmark

见 [50 个项目的实测及评分口径](../../docs/devlog/2026-12-20-native-module-comparison.md)。生成上述 DLL 和 `.truth.json` 后，把成对的文件放在同一目录。每个 DLL 文件名唯一。可选的 `families.json` 把同一项目的不同构建映射到相同的项目名，例如 `{"gcc-zlib":"zlib","clang-zlib":"zlib"}`。未指定的文件各算一个项目。

Place each stripped DLL next to its corresponding `.truth.json` produced above. The optional family map groups multiple builds of the same project by file stem. Use a new output directory for each tool build or configuration. The scripts use the installed tools and their active headless configuration. They do not run the input programs.

```powershell
$bench = 'tools/native_call_benchmark'
$data = 'out/win64'
$manifest = "$data/source/manifest.json"
$dfa = 'build/Release/dfa.exe'
$idat = 'path/to/idat.exe'
$gh = 'path/to/analyzeHeadless.bat'
python -m pip install tiktoken==0.12.0
# Once for a new input set. Omit --families for one build per project.
python "$bench/run_modules.py" prepare "$data/source" --families "$data/families.json"
python "$bench/run_modules.py" ida $idat $manifest "$data/measure"
python "$bench/run_modules.py" ghidra $gh $manifest "$data/measure"
python "$bench/run_modules.py" dfa $dfa $manifest "$data/measure"
python "$bench/score_modules.py" $manifest "$data/measure" "$data/report" --check-gaps $dfa
python "$bench/measure_session.py" $dfa $manifest "$data/session.json"
```

DFA 改动后可以直接复用两个参考工具的记录。两条命令均可追加相同的 `--only tinyxml2 pugixml` 先查子集。完整复测时省略它。采集过程按文件校验并跳过已完成项。发现残缺目录会报告错误，保留现场供检查。若工具、插件、设置或采集逻辑发生变化，请重新采集受影响的工具。启动文件的哈希不能识别所有插件或 JVM 的变化。

After a DFA change, reuse the two reference captures. Append the same `--only tinyxml2 pugixml` to both commands to request a subset. Complete captures are verified and reused. Partial directories are reported as errors. Recollect after changing the tool, plugins, settings or capture code. A launcher hash alone cannot identify a plugin or JVM change.

```powershell
python "$bench/run_modules.py" dfa $dfa $manifest "$data/candidate"
python "$bench/score_modules.py" $manifest "$data/measure" "$data/candidate-report" --dfa-captures "$data/candidate" --check-gaps $dfa
```

- `summary.json` 记录总量、项目等权均值、每个文件的结果和可选的补查。每组仅统计有合格样本的项目，缺失整份采集会中止评分。补查不改变原分数。`--check-gaps` 还会用缺失的条件分支地址查询 `asm func:ADDR`，单独统计首 4,096 行中地址和目标均匹配的条件跳转。
- `per_image.csv` 每个文件、每个工具一行。分母为零表示该文件无相应测试点。`differences.csv` 保留调用、引用、分支、跳表和实参未匹配处的 RVA。
- `measure_session.py` 逐文件、逐类命令启动 DFA 精简会话，统计首屏请求和 JSON 回复的总 token。用 `measure_call_values.py` 另测指定调用点的常量追问。
- 对照样本的编译器记录只用于校验、选取问题或评分。请将工具输出、数据库、日志、原文件及调试信息留在本地。

The report includes pooled counts, project means, per-image CSV rows and RVA-level discrepancies. An optional second query by known PC never changes the initial list score. Session costs count commands and first replies, including JSON. Keep raw decompiler output, logs, databases and binaries local.

### 附加测试 / Additional measurements

以下大文件测试只增加未映射的尾部数据，需预留足够空间放置副本和数据库。入口必须来自被测 DLL。示例地址仅适用于随报告记录的 TinyXML-2 构建。字段样本以两个独立翻译单元编译，使用 Win64 GCC 和面向 Windows 的 Clang。

The scaling test appends unmapped bytes. Budget space for each copy and database. Supply an entry RVA from the specific DLL. The example address belongs to the measured TinyXML-2 build. For the field test use Win64 GCC and Clang without LTO.

```powershell
python "$bench/measure_open.py" "$data/source/tinyxml2.dll" 9ee0 "$data/scale" --dfa $dfa --ida $idat --ghidra $gh --extra-mib 0 512 2048
$fields = "$data/fields"
python tools/bench_native_win_fields.py generate $fields
gcc -shared -O2 -s -o "$fields/gcc-ledger.dll" "$fields/ledger.c" "$fields/adjust.c"
clang -shared -O2 -s -o "$fields/clang-ledger.dll" "$fields/ledger.c" "$fields/adjust.c"
$dlls = @("$fields/gcc-ledger.dll", "$fields/clang-ledger.dll")
python "$bench/measure_fields.py" prepare $fields @dlls
python "$bench/run_reference.py" ida $idat $fields @dlls
python "$bench/run_reference.py" ghidra $gh $fields @dlls
python "$bench/measure_fields.py" score $fields @dlls --dfa $dfa
```

## 调用点分页 / Call navigation

`export_dfa_calls.py` 固定 `--json=v1` 的数值地址以保持基准可比。导出脚本默认调用 `dfa --session=full`，给脚本追加 `--session=compact` 可改用 `dfa --session` 导出紧凑正文。两种会话共用评分器。以下命令另测从调用列表到目标正文页的开销，可重复传入 `--pair`。

`export_dfa_calls.py` pins numeric JSON v1 for reproducible scoring. It calls `dfa --session=full` by default. Pass `--session=compact` to the exporter to use `dfa --session`. To measure navigation from the call list to a matching page, repeat `--pair` for each input.

```powershell
python -m pip install tiktoken
python "$bench/export_dfa_calls.py" path/to/dfa.exe "$out/tinyxml2.dll" "$out/tinyxml2.entries" "$out/tinyxml2.compact.jsonl" --session=compact --unique-export-names
python "$bench/score.py" "$out/tinyxml2.truth.json" "$out/tinyxml2.compact.jsonl" dfa
python "$bench/measure_call_pages.py" path/to/dfa.exe --pair "$out/tinyxml2.dll" "$out/tinyxml2.truth.json"
```

只选 DWARF 可核对位置、目标在直接调用列表中只出现一次的严格整数调用。用数值地址或唯一导出名识别调用。独立会话负责预读列表选样和从头翻页核对目标页及下一页，包括坐标与范围。用 `o200k_base` 统计被测路径的指令和 JSON 回复，计时为管道往返。校验用的额外查询不计费。重复目标由 `native_query` 的构造测试覆盖。

The script selects strict integer calls by DWARF site and a target unique in the direct-call list. It recognizes numeric targets and unique export names. A separate session selects sites and reads sequentially to verify each page and its successor, including coordinates and scope. It counts commands and JSON replies with `o200k_base` and times pipe round trips. Discovery and extra validation requests are excluded. The `native_query` fixtures cover repeated targets.

| `--route` | 被测路径 / Measured route |
|---|---|
| `list` (default) | `calls direct:rva:ENTRY 4096` → `explain @N` |
| `paged-list` | `calls direct:rva:ENTRY` → `next` … → `explain @N` |
| `address` | `explain call:rva:PC` |
| `read` | `explain rva:PC` → `next` … |

### 从目标函数起查 / Start with a target

`python tools/native_call_benchmark/measure_call_lookup.py DFA --pair DLL TRUTH --route row --out results.jsonl`

给 `row`、`value` 或 `frame` 加 `--caller`，用 `explain caller:rva:T,N 1` 一次选择对应调用和原指令，保留相同的来源追问。比较两次输出的 `pc`、`coverage`、`verified`、参数和来源。两种路径都从输入文件另行读取原 CALL 字节验证目标。

按严格整数样本中的目标去重，只给目标地址。用 `xref call:rva:T 1` 取首个结果，接 `explain call:@1 1`（`--route page` 使用 `explain @1`），对 xref 返回的物理位置做 `origin rva:PC,rcx` 及续页，最后 `asm rva:PC 1`。计入每次请求和原始 JSON 的 o200k_base token，耗时是会话请求到读完响应的时间。每个文件启动一个 CPU 精简会话。计时包含首条请求的等待，排除 Python 评分和进程退出。

Use `--rank 2 --slot 2` to ask about RDX at the second xref. Rank and slot are independent. Each run pays for its full xref request. If the requested row is missing, the benchmark records that outcome without choosing another site. The first four Win64 integer positions use RCX, RDX, R8 and R9.

用 `--route value --caller --slot 2 --rank 2` 查第二处直接调用的 RDX。单行里只有一个能与目标对应的调用，且所问位置有整数常量时可以省去 `origin`。只有字节或字赋值、同位置多次写入、位置错序或目标不明时继续追问。与同组选项的 `--route row` 对照。目标列表来自参考文件，调用点与追问决策只用公开回复。最后按实参宽度对照编译器记录。`register_values` 按表达式、物理位置和追问区分来源，`no_reference` 表示编译器没提供可比的值。第一至第四个整数位置各测一次时，同一处调用会产生四个任务。

没有明确写入宽度的负数继续查来源。`register_writes` 用 Capstone 在原始调用前的直线段独立核对整寄存器。该检查也覆盖没有编译器常量的调用，结果与 `register_values` 分开。

Use `--route value` with `--group strict` and `--slot 1` through `4` to measure a value question. Compare with `--route row` for a fixed origin query. Only a unique visible literal for the requested position can skip that query. Scoring uses compiler constants after the requests finish. A 32-bit register write zero-extends to 64 bits. Byte and word writes alone still need a follow-up. Check `register_values` for outcomes by source and `all` for the cost including unscored selections.

`--route frame` 问哪些可见的 Win64 整数位置指向调用者栈帧。仍从目标和第 `--rank` 条引用出发，按 `explain call:@N 1` 的唯一调用表达式或物理位置列表选择前四个寄存器中的待查位置。已显示栈地址时无需追问，只对仍是寄存器或参数名的位置追 `origin`，最后核对原始 CALL。此模式忽略 `--slot`。所有请求结束后，才使用该调用点的调试记录分组，并用独立的 Capstone 解码核对。

In `--route frame`, follow visible full-register copies only when the row omits the address. The reference checks up to 16 straight-line instructions for full MOV copies back to an RSP-relative LEA at offset 32 or higher. `direct` counts a matching displayed address, `via_origin` requires the actual LEA in the reply for that slot, and `unresolved` counts missed references, including absent slots. `wrong` is a conflicting offset. `no_reference` counts displayed addresses outside the independent check. These are physical locations. They do not establish source-level pointer types.

可选 `--group stack` 只按超过四个标量参数的目标取样，仍对第一条引用执行同样的请求。结果中 `stack` 只统计有这类编译器记录的选中点，`stack_slot` 还要求所查位置为整数。参数数目按源声明比较，栈槽的实际内容需另查写入指令。

Use `--group stack` to sample targets with more than four scalar parameters. The query sequence stays fixed. The `stack` summary scores selected hits with matching compiler records. The `stack_slot` subset requires an integer parameter at the requested position. Arity follows the source declaration. Validate actual stack values separately against the stores.

用 `--route row --group stack --slot 5 --bits 32 --rank 2` 可以查第二条引用的第五个参数。位置 5 到 12 对应调用时 RSP+32 到 RSP+88，宽度事先指定为 8、16、32 或 64 位。唯一调用行已给出该位置、宽度和常量时省去追问，否则查对应的 `origin` 并读完续页。所有请求完成后才按编译记录评分。此时 `stack_slot` 包含宽度吻合的标量，`stack_values` 区分表达式、物理赋值和追问结果。缺少独立常量的记录与只证实一条路径的回答均不计作确定匹配。需要含 `stack_at_rsp` 和 `stack_types` 的真值文件。

For positions 5 to 12, set `--group stack` and choose `--bits` before discovery. For example, `--slot 6 --bits 64` asks for the bits at RSP+40. A single unambiguous value avoids the follow-up. The benchmark still checks the physical CALL. The `stack_slot` subset now includes matching-width scalars. `stack_values` reports expression, physical store and origin outcomes separately. Neither `path` nor `no_reference` counts as a definitive match.

加 `--follow-store` 可测继续追查寄存器的成本。栈来源只有一条普通 MOV 写入且更早的来源未解时，按该写入地址查询源寄存器并取完续页。汇总的 `store_followups` 统计启动这种追问的任务数，`requests` 计入续页。常量评分仍只看原来的栈查询。

Add `--follow-store` to count a register lookup when the stack origin contains just a single plain MOV with an unresolved earlier source. The benchmark asks for the source register at the store and reads the continuation pages. `store_followups` counts tasks that trigger this lookup. `requests` includes the extra pages. The stack constant score uses only the original stack query.

### 已知常量的实际查询成本

`python tools/native_call_benchmark/measure_call_values.py DFA --pair DLL TRUTH --out values.jsonl`

同一命令加 `--source register` 或 `--source address`，在整数、浮点和栈传参三类调用中，选取 Win64 前四个位置里编译器记录了不同于传参位置的源寄存器，或记录了具体地址的 64 位整数位置。寄存器模式按同一通用寄存器的别名计分，地址模式将 `image+0xRVA` 换算成数值。位置缺失、歧义、只见原传参寄存器或地址没有具体数值时，每个缺口追问一次 `origin`。单看首答用 `first_tokens`，总量包含实际追问。`origin_requested` 只计成本，`direct_different` 也可能是等值副本。

Use `--source register` or `--source address` to measure first-row evidence at integer positions in the first four Win64 slots. A compiler-recorded source must be a different register from the ABI location or a concrete address in a 64-bit slot. Register aliases count as the same GPR. Address matches compare numeric values after relocation. Each missing or ambiguous slot, unchanged ABI register or unavailable address costs one actual `origin` request. Compare `first_tokens` with the total including follow-ups. `origin_requested` measures cost only. A `direct_different` register may hold an equivalent copy.

按严格整数调用记录挑选编译器给出常量的位置。每个地址先取一行 `explain call:rva:PC 1`，同一调用的各个位置共用这一行。只有没有明确数值的位置才继续请求 `origin`。按参数位宽与编译记录核对，显示的错误值直接计错。把有序参数、物理寄存器、追加查询和无法判定分别计数。每个调用点的成本包含实际请求和原始回复，计时包含会话通信，不含启动和评分。已知地址的任务不包含 xref。

For strict integer calls, sample operands with compiler-recorded constants. Read one focused row per address, then request `origin` only for positions without a definite value. Score ordered expressions, physical writes and follow-ups separately. Incorrect visible values count as wrong without a retry. Costs include the actual requests and wire replies. Timings include session communication and exclude startup and scoring. This task starts at a known call address.

给 `measure_call_values.py` 增加 `--extra`，可另测 Win64 前四个位置的 XMM 常量，以及第五个及以后的栈常量。先用当前的 `ground_truth.py` 生成包含 `stack_at_rsp` 的对照文件。只计编译器记录了具体位置与数值的标量。按原始位比较浮点数，区分正负零。寄存器未直接得到答案时追问一次对应的 `origin`。没有可读栈值时记为未解。每类同时给出按二进制内目标等权的首答率、最终正确率和逐值计数。

Pass `--extra` to `measure_call_values.py` with freshly generated truth files to score XMM and outgoing stack constants separately. Require a recorded location and a scalar literal. Check floats by their bits, including signed zero. A missing XMM value costs one lane-specific origin query. The report distinguishes exact values, wider or narrower ordered expressions, incorrect answers and unresolved inputs. Each target in each binary has equal weight within its group.

使用 `--extra --follow-stack` 可按需追查缺失的物理栈值。只在结果中已有的值不足以作答时追加 `origin rva:PC,mem32[rsp+32]` 一类请求。按声明选宽度时，若具体函数的固定 CFA 参数位置和调用方的 RSP 偏移能对上，以该位置类型为准。记录 `concrete_slots` 以区分它与源码序号不同的情况。带有额外覆盖限制的匹配另记 `path`，不计入确定正确。

With `--extra --follow-stack`, a missing stack value costs one query at the exact RSP offset. If the target has a fixed CFA location for a formal at that same offset, use its physical type for this query and keep the original source signature for arity checks. A matching value with a qualified scope is reported as `path` and excluded from the definite score.

The query never uses the compiler's call-site address to select or retry a result. `verified` checks the E8 destination from the binary and a CALL at that PC in the assembly reply. `source_nonempty` counts origin replies with at least one line. It does not prove the final value. Arity, slot order and known register constants are scored only for selected hits with independent compiler records in the requested group. A repeated target on a page is ambiguous. This measures a reader's ability to attribute one answer from that reply, separately from the full-function benchmark.

`strict_slot` further requires the requested integer position to exist. `origin_constants` separately compares a single literal move or self-zeroing instruction on a known predecessor path to a compiler-recorded constant at that position. Compare at parameter width, applying zero extension on 32-bit writes. Exclude unknown constants and report partial paths, multiple source rows and unsupported expressions as unresolved.

## 评分口径 / Scoring

- `historical_strict` 限于 1–4 个整数或指针参数，调用点 DWARF 给出所有预期寄存器位置。`historical_integer` 允许位置证据缺失，但要求已有证据一致。脚本另报告所有类型分组、冲突、无法确认的签名和未覆盖的候选。
- 完整伪调用必须显示可核对的目标和有序参数。寄存器快照、标明物理输入的位置和裸调用计入各自的覆盖量。DFA 依据普通 `explain` 输出和公开分页的行 RVA。融合行仅在该行范围内能核对唯一机器调用时得分。IDA 和 Ghidra 的内部调用位置用于定位实际伪 C，参数以显示为准。
- 常量指标只使用 DWARF 独立给出字面整数的参数槽，在参数宽度内比较原顺序。脚本分开计数相符、确实错误、无法判定及未展示。复杂表达式和以寄存器名代替实际值的项可能无法判定。
- `targets` 先按实际目标 RVA 计算各个命中比例，再对目标等权求平均。同一目标的重复调用不会增加它在均值里的权重。
- 按剥离后二进制的 SHA-256 和结果 JSONL 保留实验记录。源文件位置和纯文本的参考工具输出可以仅在本地保存。公开报告可以使用聚合计数。代码冻结后的留出测试固定使用相同提取和评分规则。

- `historical_strict` covers one to four integer or pointer parameters with all expected register locations recorded in call-site DWARF. `historical_integer` permits missing locations when recorded evidence agrees. The script also reports other signatures, conflicts, and cases without enough independent evidence.
- A complete invocation shows an identifiable target and ordered arguments. Register snapshots, physical input annotations, and raw calls have separate coverage counts. DFA uses normal `explain` output and the source RVA from public pagination. A folded row receives credit only when the matching machine call can be attributed uniquely. The reference tools' internal call locations identify expressions in the actual pseudocode. Argument counts come from the display.
- The constant metric compares literal integers independently supplied by DWARF in their original slots, modulo each argument's width. Counters distinguish matches, provable errors, unresolved expressions, and absent operands. A register expression can be too little evidence to decide literal equality.
- `targets` averages each actual target RVA's match rate with equal weights. Repeated call sites for one callee do not increase its weight in this mean.
- Keep the SHA-256 of stripped inputs and the raw JSONL as experiment records. Source paths and reference pseudocode may remain local while aggregate counts can be published. Holdout evaluation keeps the extraction and scoring rules fixed after the code freezes.
