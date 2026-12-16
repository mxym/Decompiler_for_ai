# Win64 直接调用的独立对照 / Independent Win64 direct call comparison

最终版 `76b7f58` 对比原主线 `8138f75`，开发组严格命中为 1111/1545，Hex-Rays 为 1227/1545，Ghidra 为 1391/1545。严格分数核对有序表达中的调用目标与参数个数。实参值另外核对，最终命中 600/812 个独立已知常量。原主线的严格分为 0，仍展示 869 个寄存器快照和 675 个裸调用，1 个位点没有可定位的调用文本。

Final revision `76b7f58` scored 1,111/1,545 strict development calls, compared with 1,227/1,545 for Hex-Rays and 1,391/1,545 for Ghidra. The strict score checks the displayed target and argument count in an ordered expression. A separate check matched 600/812 independently known constants. Baseline `8138f75` scored zero ordered expressions under this criterion and still displayed 869 register snapshots and 675 raw calls. One site had no attributable call text.

第三组揭封后，同代码 O1 带名与去名的严格分分别为 808/2713 和 800/2713，O3 为 96/417 和 98/417。首次盲测原分另列。两版在同一 269,562 条真实查询上的整页汇编为 2278→1268，新增错误、空正文和整页汇编均为零。四会话墙钟正序 19.047→20.984 s，反序 17.530→20.477 s。Windows 56/56，WSL 55/55。 [复现步骤](../../tools/native_call_benchmark/README.md)

In the third post-reveal set, the O1 binaries scored 808/2,713 with export names and 800/2,713 with exports disabled on the same machine code. The O3 scores were 96/417 and 98/417. The original sealed scores are preserved below. Across 269,562 identical real queries, full-assembly pages went from 2,278 to 1,268, with zero added errors, empty bodies, or full-assembly pages. Four-session wall time rose from 19.047 to 20.984 s in baseline-first order and from 17.530 to 20.477 s in candidate-first order. Windows passed 56/56 tests and WSL passed 55/55. [Reproduction guide](../../tools/native_call_benchmark/README.md)

开发集采用 TinyXML-2 10.0.0、pugixml 1.14、Dear ImGui 1.90.9 的 x64 PE DLL。构建使用 MinGW GCC 15.2.0、binutils 2.46.0、`-O2 -gdwarf-5`。剥离后的输入与 DWARF 载体的映射 `.text` 字节逐个一致。三个工具从新的分析会话或数据库按相同 PE 导出和展开表入口升序查询。对照工具为 Hex-Rays 9.2.0.250908 和 Ghidra 12.1 DEV，均用 Win64 调用约定。

The development corpus contains x64 PE DLLs for TinyXML-2 10.0.0, pugixml 1.14, and Dear ImGui 1.90.9 built with MinGW GCC 15.2.0, binutils 2.46.0, and `-O2 -gdwarf-5`. The stripped PE and its DWARF carrier have identical mapped `.text` bytes. Each decompiler starts in a new session or database and queries the same ordered PE export and unwind entries. The references are Hex-Rays 9.2.0.250908 and Ghidra 12.1 DEV with the Win64 calling convention.

[复现步骤和脚本 / Reproduction commands and scripts](../../tools/native_call_benchmark/README.md)

## 开发集 / Development corpus

| 工具或版本 / Tool or revision | 严格目标与参数数 / Strict target and arity | 宽口径整数 / All consistent integer sites | 812 个严格槽位的已知常量匹配 / Constant matches across 812 strict slots |
|---|---:|---:|---:|
| DFA `8138f75` | 0/1545 | 0/2614 | 0 |
| DFA 实验原型 `t91b` | 948/1545 | 1533/2614 | 227 |
| Hex-Rays | 1227/1545 | 1741/2614 | 682 |
| Ghidra | 1391/1545 | 2395/2614 | 667 |
| DFA 第一次集成快照 / First integration snapshot | 132/1545 | 180/2614 | 1 |
| DFA 第二次集成快照 / Second integration snapshot | 769/1545 | 1249/2614 | 311 |
| DFA 第三次集成快照 / Third integration snapshot | 1043/1545 | 1599/2614 | 461 |
| DFA 第四次集成快照 / Fourth integration snapshot | 1111/1545 | 1701/2614 | 611 |
| DFA 第五次集成快照 / Fifth integration snapshot | 1004/1545 | 1570/2614 | 562 |
| DFA 第六次集成快照 / Sixth integration snapshot | 1104/1545 | 1690/2614 | 603 |
| DFA 第七次集成快照 / Seventh integration snapshot | 1104/1545 | 1691/2614 | 601 |
| DFA 第八次集成快照 / Eighth integration snapshot | 1105/1545 | 1692/2614 | 601 |
| DFA 第九次集成快照 / Ninth integration snapshot | 1105/1545 | 1692/2614 | 601 |
| DFA 第十次集成快照 / Tenth integration snapshot | 1128/1545 | 1724/2614 | 609 |
| DFA 第十二次集成 `76b7f58` / Twelfth integration | 1111/1545 | 1705/2614 | 600 |

| 开发库 / Library | `76b7f58` 严格 / Strict | Hex-Rays | Ghidra | `76b7f58` 常量 / Constants | Hex-Rays | Ghidra |
|---|---:|---:|---:|---:|---:|---:|
| TinyXML-2 | 120/139 | 64/139 | 131/139 | 17/20 | 20/20 | 19/20 |
| pugixml | 136/226 | 226/226 | 226/226 | 10/12 | 12/12 | 12/12 |
| Dear ImGui | 855/1180 | 937/1180 | 1034/1180 | 573/780 | 650/780 | 636/780 |

主线基线可由 8138f75 构建。t91b 与集成快照是同一实验期间保存的本地构建，用来记录开发过程。

Build the mainline baseline from 8138f75. The t91b prototype and the integration snapshots were local development builds kept for comparison within this experiment.

严格集的 1545 个 E8 调用全部有相符的目标声明、调用方边界和参数寄存器记录。宽口径增加了部分 DWARF 位置记录缺失但已有记录相符的调用。另记录了 11 个位置记录无法与源声明对齐的整数调用、549 个栈参数调用、315 个变参调用、255 个含浮点参数或返回值的调用、288 个零参调用、146 个可能涉及隐藏参数或返回存储的调用和 69 个其它 ABI 类型。

The strict set consists of 1,545 E8 calls with matching callee declarations, verified caller boundaries, and all expected DWARF register locations. The broader set includes calls with missing location records whose available records agree. Additional groups contain 11 integer calls whose location records could not be aligned with the source declarations, 549 stack-argument calls, 315 variadic calls, 255 calls with a floating-point argument or result, 288 zero-argument calls, 146 calls with a potentially hidden operand or result buffer, and 69 other ABI cases.

严格集覆盖 315 个独立目标。每个目标先计算命中比例，再等权平均，t91b、Hex-Rays、Ghidra 和第二次集成的结果依次为 60.53%、77.99%、85.87% 和 47.05%。第二次集成有 170 个目标至少恢复一个调用，116 个目标的全部严格调用均恢复。

The strict set covers 315 distinct targets. Giving every target equal weight yields 60.53% for t91b, 77.99% for Hex-Rays, 85.87% for Ghidra, and 47.05% for the second snapshot. That snapshot recovered at least one call for 170 targets and all strict calls for 116 targets.

| 严格集结果 / Strict results | Hex-Rays | Ghidra |
|---|---:|---:|
| 多报 / Too many arguments | 288 | 118 |
| 少报 / Too few arguments | 23 | 1 |
| 函数恢复失败或没有可核对的调用文本 / Missing function or attributable call text | 7 | 35 |
| 常量确错 / Provably wrong constants | 0 | 1 |
| 常量表达式无法核对 / Constants unresolved from display | 101 | 126 |
| 常量未展示 / Constants absent | 29 | 18 |

Hex-Rays 的 GNU 自动识别会改变调用约定。对照显式设为微软编译器配置，然后等待自动分析。只查询 ImGui 中带真值的调用者时，Hex-Rays 得到 827 个严格命中。按全部 PE 入口查询的独立数据库得到 937。两种序列的差异反映分析历史，主表采用可由剥离输入自行生成的全部入口序列。Ghidra 的 IR 与实际 C 分别提取，只有可在 C 文本定位的调用才进入主表。[Hex-Rays ctree API](https://python.docs.hex-rays.com/classida__hexrays_1_1cexpr__t.html) [Ghidra decompiler results API](https://github.com/NationalSecurityAgency/ghidra/blob/master/Ghidra/Features/Decompiler/src/main/java/ghidra/app/decompiler/DecompileResults.java)

IDA's GNU auto-detection can change the calling convention. The benchmark configures the Microsoft compiler profile before analysis. An exploratory ImGui run querying just the functions with ground truth scored 827 strict matches. A fresh database queried in complete PE-entry order scored 937. The table uses the entry list derived from the stripped input. It counts Ghidra calls when the decompiled C contains the expression associated with the IR operation.

在一个真实的单参数调用中，调用前清零 EDX 是路径汇合的默认值，返回成功时由 RAX 覆盖。Hex-Rays 在 C 中列了 4 项，Ghidra 正确列出 1 项。另一个双参数调用在确认 R8/R9 进入读取前先遇到间接调用，Ghidra 显示 4 项，Hex-Rays 正确列出 2 项。单纯观察调用前寄存器写入，或在一个未知调用处观察还未被覆盖的寄存器，都不足以确认额外实参。

In one real one-argument call, EDX is cleared to supply a default along the other branch and overwritten by RAX on the call path. Hex-Rays displayed four arguments and Ghidra displayed one. For a two-argument call whose callee reaches an indirect call before any verified R8 or R9 read, Ghidra displayed four and Hex-Rays displayed two. A recent write in the caller and a live register at an opaque transfer each need further evidence before they establish another argument.

## 第一次集成 / First integration

132 个严格命中中，96 个与旧实验原型重合，36 个为新增。旧实验原型的 852 个退化全部可以定位。720 个目标的布局没有闭合，125 个目标没有可用布局，7 个闭合布局被调用方的额外准备检查拒绝。未闭合的 720 个中，397 个带未知槽，282 个有编码声明但仍未闭合，16 个同时缺少调用方达到定义。调用者分析窗口不完整没有导致这一组退化。这份快照作为保守化导致严重覆盖下降的对照。

The first snapshot retained 96 previous strict matches and added 36. The 852 lost matches partition into 720 open callee layouts, 125 missing layouts, and seven accepted layouts blocked by additional caller preparation. Among the 720 open layouts, 397 had unknown slots, 282 already had encoded declaration evidence, and 16 also lacked a reaching caller definition. The caller window and partial-scope gates did not cause these losses.

最初有 53 个退化项被记为未见。逐行分页与独立解码后，全部能定位到条件折叠中的裸调用、快照或物理位置提示。这一组没有正文截断或汇编回退。评分工具据此扩展了同一唯一归属检查，使它也覆盖折叠的未完整调用。完整有序调用的分数保持 132。严格组确知的 812 个常量位置，只有 1 个匹配，10 个无法核对，801 个未出现在完整调用中。

An initial diagnostic labeled 53 lost matches as absent. Per-row pagination and independent disassembly located all 53 as raw calls, snapshots, or physical input annotations folded into conditions. There were no truncations or assembly fallbacks among those 53. The diagnostic now uses the same unique-attribution check for folded incomplete calls. The complete-invocation count remains 132. Of 812 independently known constant slots, one matched, 10 remained unresolved, and 801 were absent from a complete call.

同样的三库入口、普通会话、4096 行预算，按基线、快照、快照、基线运行。正文 token 使用 `o200k_base` 计算，1,526,700 至 1,542,718，增加 1.05%。串行 p50/p90/p95 分别从 86.7/338.6/577.1 μs 变为 94.2/355.6/598.4 μs。新会话重跑和入口逆序的正文、scope、错误位、截断位一致。主线 `8138f75` 的干净 Release 构建通过 Windows 55/55、WSL 54/54 CTest，两端 GPU 测试均实际通过。

Using the same three libraries, regular sessions, and a 4,096-row budget, the timing order was baseline, snapshot, snapshot, baseline. The `o200k_base` body token count increased by 1.05%, from 1,526,700 to 1,542,718. Serial p50, p90, and p95 changed from 86.7, 338.6, and 577.1 μs to 94.2, 355.6, and 598.4 μs. Fresh and reverse-order sessions produced the same bodies, scopes, error flags, and truncation flags. Clean Release builds of `8138f75` passed 55/55 Windows CTests and 54/54 WSL CTests, including the GPU tests on both platforms.

## 第二次集成 / Second integration

第二次快照保留实验原型的 605 个严格命中，新增 164 个，仍有 343 个旧完整调用降级。193 个因额外准备检查被拒绝，139 个布局未闭合，10 个没有可用布局，1 个缺少调用方定义。严格集另外显示 498 个含物理输入标注的调用、245 个寄存器快照、32 个裸调用，1 个未能核对。严格集与宽整数集均未观察到明确的目标、数量或顺序错误。812 个常量位置中，311 个匹配，72 个无法核对，429 个未出现在完整调用中。

The second snapshot retained 605 strict prototype matches, added 164, and lost 343. The additional preparation check rejected 193, 139 layouts were open, 10 were unavailable, and one lacked a reaching caller definition. Other strict results were 498 calls with physical input annotations, 245 register snapshots, 32 raw calls, and one unavailable call. The strict and broader integer sets had no confirmed target, count, or order errors. Of 812 constant slots, 311 matched, 72 were unresolved, and 429 were absent from complete invocations.

193 个额外准备拒绝包括 120 个栈写、35 个通用寄存器写、15 个 SIMD 写和 23 个搜索限额。真实的局部暂存包括调用前 `lea rdx,[rsp+40]`、写入 `[rsp+40]`，再由已证实的第二参数传递其地址。也有调用前清零 XMM、调用刚返回就立刻覆盖该 XMM 的中间状态。对照的 MSVC 六参探针确实在 `[rsp+32]` 和 `[rsp+40]` 准备两个额外值，目标分别读取对应的栈位置。

Of the 193 preparation rejections, 120 involved stack writes, 35 GPR writes, 15 SIMD writes, and 23 search limits. One temporary is addressed with `lea rdx,[rsp+40]`, filled before the call, and passed by its address in the verified second slot. Another case zeros an XMM register before the call and overwrites it immediately after return. The MSVC six-argument control has additional arguments at `[rsp+32]` and `[rsp+40]`, which the target reads from the corresponding stack positions.

pugixml 的 `xpath_variable_set::add(rcx,rdx,r8d)` 显示为 `add(rcx,rdx,2)`，实参常量有独立记录。另一个调用从完整的 `sub_3260(rcx,rdx,r8)` 降为 `call +0x3260 [in rcx,r8=0x800]`。这里得到了正确的 R8 常量，同时失去完整布局及 RDX 的角色。TinyXML-2 的 `SetStr(rcx,rdx=rbp,0)` 降为原寄存器写入快照和 `[in rcx]`，信息增加来自基线原先未标注的 RCX 位置，参数顺序的可读性下降。

For pugixml, `xpath_variable_set::add(rcx,rdx,r8d)` became `add(rcx,rdx,2)`, with independent evidence for the literal. Another call changed from `sub_3260(rcx,rdx,r8)` to `call +0x3260 [in rcx,r8=0x800]`, exposing a correct R8 constant while losing RDX's role and the complete layout. TinyXML-2's `SetStr(rcx,rdx=rbp,0)` changed to a snapshot with `[in rcx]`, adding an RCX annotation relative to main while losing the prototype's visible argument order.

位置记录与源声明无法对齐的扩展组里有 4 个调用，源声明含三个形式参数，完整二进制实际调用的是 GCC 的 `.isra.0` 特化。两个目标入口都在读取前覆盖 R8D，只接收 RCX/RDX 两个物理位置。记录保留源参数数和物理位置数。

Four calls in the additional location group reach GCC `.isra.0` clones of two three-parameter source functions. Both callee entries overwrite R8D before reading it and accept two physical inputs in RCX and RDX. The observations retain both the source parameter count and the physical layout. [GCC interprocedural scalar replacement](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html#index-fipa-sra)

开发集 token 从 1,526,700 变为 1,542,801，增 1.05%。在相同配对方法中，p50/p90/p95 从 96.1/359.9/584.5 μs 变为 101.8/393.3/642.9 μs。带 inline assembly 标记的函数从 1302 降为 1158，整页汇编和截断均无新增。第二次快照的 Windows CTest 为 52/56，暴露了 DWARF 链接名冲突、PDB 公开符号冲突、带内存交换的调用显示边界，以及一项检查匿名直接目标字面形式的断言。

Development corpus tokens increased by 1.05%, from 1,526,700 to 1,542,801. Using the same paired method, p50, p90, and p95 rose from 96.1, 359.9, and 584.5 μs to 101.8, 393.3, and 642.9 μs. Functions with an inline assembly marker fell from 1,302 to 1,158 with zero new full-assembly scopes or truncations. The second snapshot passed 52/56 Windows CTests. The four failures exposed a DWARF linkage conflict, a PDB public symbol conflict, an exchange-before-call rendering boundary, and an assertion on the spelling of an anonymous direct call.

## 第三次集成 / Third integration

第三次快照保留原型的 794 个调用，新增 249 个，丢失 154 个，涉及 65 个独立目标。44 个目标没有任何严格命中。带导出名的目标命中 960/1272，原型为 847/1272。匿名目标为 83/273，原型为 101/273。按目标等权准确率 58.56%，原型为 60.53%。丢失项中，93 个布局未闭合，49 个被额外准备检查拒绝，10 个无布局，1 个缺必需定义，1 个已有绑定未在最终正文显示完整形式。

The third snapshot retained 794 prototype matches, added 249, and lost 154 across 65 targets. Of those targets, 44 had no strict match. Exported targets improved from 847/1,272 to 960/1,272. Anonymous targets fell from 101/273 to 83/273. Equal-weight target accuracy was 58.56%, compared with 60.53% for the prototype. Among the lost sites, 93 layouts were open, 49 were blocked by extra preparation checks, 10 were unavailable, one lacked a required definition, and one bound call failed to appear as a complete invocation.

评分器现在按明确转换的类型和位宽求整数字面量，再在 DWARF 参数宽度内比较。所有快照都用其已保存原始正文重新计算，参考工具和原型的常量计数未变。第三次快照的 812 个常量位置，461 个匹配，133 个无法核对，217 个未在完整调用展示，1 个源码表示数值不符。该机器调用通过 R8D 传入 int `-1`，DFA 显示 `u16(-1)`，Ghidra 显示 `0xffff`。两者均显示数值 65535。目标只把 R8W 写入字段，两种显示在目标消费的低 16 位上都相符。

The scorer evaluates explicit-width casts of integer literals before comparing at the DWARF parameter width. All snapshots were rescored from their original saved bodies. The reference and prototype constant counts remained the same. Of 812 constant slots in the third snapshot, 461 matched, 133 were unresolved, 217 were absent from complete calls, and one differed at source width. For that machine call, the caller passes int `-1` in R8D. DFA displays `u16(-1)` and Ghidra displays `0xffff`, both numerically 65535. The callee stores only R8W, and both displayed values match those consumed 16 bits.

第三次快照通过 Windows 56/56 CTest。原 DWARF/PDB 冲突断言继续验证拒绝不相符的签名。相邻原子交换和 E8 的地址单独核对，未把交换前的 RDX 值带进调用。普通正文 token 增 0.86% 至 1,539,901，错误和截断无新增。5 个真实包装函数由伪 C 退回汇编，另 1 个异常析构片段从汇编恢复伪 C。5 个退回处保留机器语义，其中两个把局部对象指针传入现有参数，三个为变参包装。首访 p95 从 615.4 到 647.8 μs，同会话热查询 p95 从 44.8 到 43.6 μs。新会话和逆序的正文与 scope 一致。

The third snapshot passed 56/56 Windows CTests. The original DWARF and PDB conflict assertions still require rejection of conflicting signatures. The checks also verify the addresses of the atomic exchange and the following E8, and that the call uses RDX after the exchange. Regular body tokens increased 0.86% to 1,539,901, with no new errors or truncation. Five wrappers reverted to assembly and one unwind fragment recovered pseudo-C. The five assembly views preserve the instructions. Two pass a local object's address in an existing slot and three wrap a variadic call. First-visit p95 rose from 615.4 to 647.8 μs, while same-session warm p95 fell from 44.8 to 43.6 μs. Fresh and reverse-order sessions produced the same body and scope.

## 第四次集成 / Fourth integration

第四次快照按目标等权准确率为 63.99%。有命名 PE 导出的目标命中 997/1272，无命名导出的目标命中 114/273，原型分别为 847/1272、101/273。三个库的匿名调用依次为 TinyXML-2 2/10、pugixml 81/171、Dear ImGui 31/92。812 个常量中 611 个匹配，11 个表达式无法核对，190 个未出现在完整调用中，已核对的源码常量无错误。

The fourth snapshot's equal-weight target accuracy was 63.99%. Targets with named PE exports scored 997/1,272 and those without named exports scored 114/273. The prototype scored 847/1,272 and 101/273. Anonymous-target matches by library were TinyXML-2 2/10, pugixml 81/171, and Dear ImGui 31/92. Of 812 constant slots, 611 matched, 11 remained unresolved, 190 were absent from complete calls, and no verified source constant differed.

栈参数分组的两个源数差异定位到同一 GCC `.isra.0` 克隆。源码的五参经优化变成四个实际通用寄存器位置。调用方从局部 `[rsp+40]` 把指针载入 R9，目标在两个出口都通过该指针写结果，完整代码没有入站栈参数读取。此前五个整页退回汇编的开发调用者恢复伪 C，栈写和变参包装仍保留。开发正文 token 增 0.64%，整页汇编 133 到 132，inline assembly 1302 到 1105，错误和截断无新增。

Two declared counts in the stack group differed at a single GCC `.isra.0` clone. Its five source parameters become four physical GPR inputs. The caller loads a pointer from a local `[rsp+40]` slot into R9. Both exits write through that pointer and the complete target has no inbound stack argument reads. All five development wrappers that previously reverted to assembly recovered pseudo-C while preserving the stack writes and variadic setup. Development body tokens grew 0.64%. Full-assembly scopes shifted from 133 to 132 and inline assembly from 1,302 to 1,105, with no new errors or truncation.

独立体验抽样从无 COFF 符号或 `.symtab` 的 Ninja、CMake、Python 3.9 运行库、libxml2、SQLite、libstdc++ 各取 128 项。每个程序按函数体积四分位，在每档按 RVA 等距选取入口。768 项无新增整页/inline 汇编、错误或截断，44 项去除 inline assembly 标记，1 项消除截断，token 增 1.22%。普通会话 256 行预算，正反顺序两轮的查询用时分别为 277→324 ms 和 304→350 ms，p95 分别为 810→1109 μs 和 896→1111 μs。开发集普通会话首次查询 p95 为 544→671 μs，同会话热查 p95 为 43→51 μs。

The independent experience sample took 128 entries each from stripped builds of Ninja, CMake, Python 3.9, libxml2, SQLite, and libstdc++. Entries were chosen by evenly spaced RVAs in each function-size quartile. None of the 768 queries acquired a full-page assembly scope, an inline assembly marker, an error, or truncation. The inline assembly marker disappeared on 44 queries and truncation disappeared on one. Tokens increased 1.22%. With regular sessions and a 256-line budget, query time summed to 277→324 ms on the first run and 304→350 ms with the order reversed. The p95 values were 810→1,109 μs and 896→1,111 μs. On the development set, first-visit p95 was 544→671 μs and same-session warm p95 was 43→51 μs.

Python 的 `PyCMethod_New` 仍可能重复展示寄存器快照与 `[in …]`。CMake 的短路条件中，导入函数的完整模块名与逻辑否定并列，反复展开时读起来冗长，原 E8 目标地址保持正确。SQLite 的短路条件恢复保留了第二次内存读取和调用先后，并减少了 30 token。这三种实测反映了显示顺序、正文长度和可定位性各有差别，需逐一核对。

Python's `PyCMethod_New` can show a register snapshot followed by an `[in …]` annotation that repeats slots. CMake's short-circuit expressions can repeat a full import module name beside a logical negation. The original E8 target remains identifiable. SQLite's recovered short-circuit expression preserves the second memory read and the following call while saving 30 tokens.

## 第五次集成 / Fifth integration

与第四次相比，第五次新增 3 个严格命中，主评分少记 110 个原先完整的调用和 49 个原先可见的正确常量。109 个调用的布局已有编码声明，因额外的寄存器准备检查退回不完整表达。余下 1 个与同目标调用折叠在同一短路行。按机器指令确认两个 E8 和求值顺序后，第二个调用的表达式也确实可见。主评分在此仍遵循一行唯一机器调用的保守归属条件。新增 3 个严格命中均来自调用方部分控制流中独立可证的局部直接调用。

The fifth snapshot adds three strict matches and the primary scorer no longer credits 110 previously complete sites or 49 previously visible correct constants. For 109 sites with encoded declarations, the extra register preparation rule caused an incomplete rendering. One additional site shares a short-circuit row with another call to the same target. Disassembly confirms both E8 instructions and their order, and both expressions appear on the page. The primary score keeps the conservative unique-call-per-row attribution rule. All three added strict matches come from locally verified direct calls in a partially recovered caller.

Python 的重复物理位置已经去除，寄存器赋值保留。CMake 的第一次模块限定调用用括号与逻辑否定区分，第二次使用短名，并保留目标地址。与第四次成对测试，三库首访 p95 为 669→672 μs，热查为 49→42 μs。独立抽样首访 p95 为 1208→1129 μs，正文少 470 token，scope、错误和截断均一致。Windows CTest 56/56，通过 COFF 已知符号和冷分页的核查。

The repeated physical slot annotations disappeared in the Python examples while register assignments remained visible. In CMake, parentheses distinguish the first module-qualified import invocation from logical negation. The repeated invocation uses the short name and retains its target address. Paired against the fourth snapshot, development first-visit p95 was 669→672 μs and warm p95 was 49→42 μs. In the independent sample, first-visit p95 was 1,208→1,129 μs and body tokens fell by 470, with identical scopes, errors, and truncation. All 56 Windows CTests passed, including COFF symbol identity and fresh pagination.

## 第六次集成 / Sixth integration

TinyXML-2、pugixml 和 Dear ImGui 分别恢复 109、136、859 个严格调用。命名目标命中 990/1272，匿名目标命中 114/273，315 个目标等权命中率 63.50%。其余严格样本有 183 个寄存器快照、143 个物理输入标注、113 个裸调用、2 个无可归属表达式。可核对的严格集和宽整数集没有发现目标、数量或顺序错误。812 个常量位置有 603 个匹配、11 个无法从正文求值、198 个未出现在完整调用中。

TinyXML-2, pugixml, and Dear ImGui recovered 109, 136, and 859 strict calls respectively. Named targets scored 990/1,272 and anonymous targets 114/273. Equal weighting across the 315 targets yielded 63.50%. The other strict records comprised 183 register snapshots, 143 physical input annotations, 113 raw calls, and two calls without an attributable expression. The strict and broader integer sets had zero confirmed target, count, or order errors. Of 812 known constant slots, 603 matched, 11 could not be evaluated from the body, and 198 were absent from complete calls.

第六次快照相对第五次恢复 100 个严格调用和 41 个正确常量。严格集仍较第四次少 7 个完整调用。开发正文 1,526,700→1,536,142 token，增加 0.62%。普通会话中，首访 p95 为 544.9→648.5 μs，热查询 p95 为 42.2→34.8 μs。768 条独立首访抽样的 p95 为 838.4→1,167.4 μs，总墙钟时间 0.565→0.625 s。两组新建会话和逆序核验中，正文、范围和分页状态一致。

The sixth snapshot recovered 100 strict calls and 41 verified constants from the fifth snapshot. It scored seven fewer complete calls than the fourth. Development body length increased 0.62%, from 1,526,700 to 1,536,142 tokens. Regular-session first-visit p95 was 544.9→648.5 μs. Warm p95 was 42.2→34.8 μs. The 768-query independent first-visit sample measured 838.4→1,167.4 μs at p95 and 0.565→0.625 s wall time. Fresh and reverse-order checks agreed on the body, scope, and pagination state.

Windows Release 通过 56/56 CTest。WSL Release 在同一 D 盘工作区第一次通过 49/55。4 个失败源于 DrvFS 拒绝文件时间戳修改，另外两个在搜索 40 GiB 逻辑稀疏测试文件时达到原 90 秒超时。将这 6 项的短寿命夹具放在 WSL 的 `tmpfs` 后，以同一普通用户、同一二进制和原命令重跑，全部通过。GPU off 用时 1.64 s，GPU on 用时 22.90 s。构建、持久缓存和日志在 D 盘。此次 WSL 记录为 49 项原跑通过和 6 项等价命令复跑通过。

The Windows Release passed all 56 CTests. The initial WSL Release run on DrvFS passed 49 of 55. DrvFS denied timestamp writes in four tests, and two reached the original 90-second limit when searching a 40 GiB logical sparse fixture. The six original test commands passed with the same unprivileged user and binary after moving only the short-lived fixtures to WSL `tmpfs`. The GPU-off and GPU-on commands took 1.64 s and 22.90 s. Builds, persistent caches, and logs stayed on the workspace drive. The Linux record comprises 49 first-run passes and six equivalent-command rerun passes.

### 第一轮封存对照 / First sealed comparison

额外五个官方项目的输入、独立真值和参考工具输出均在第六次快照冻结前固定。严格样本 862 个、独立目标 177 个。DFA 普通正文匹配 278 个，原主线 0 个，Hex-Rays 647 个，Ghidra 738 个。宽整数集 1362 个样本，三种工具分别匹配 518、1007、1174 个。目标等权命中率依次为 34.48%、78.07%、91.62%。259 个独立常量中，DFA 匹配 132 个，1 个无法求值，126 个未出现在完整调用；Hex-Rays 匹配 211 个，Ghidra 匹配 205 个。完整调用结果没有观察到可确认的目标、数量、顺序或常量错误。具名 C++ 模板目标是主要覆盖缺口。

The additional five upstream projects were fixed before freezing the sixth snapshot, together with the compiler evidence and reference outputs. The strict set contained 862 calls and 177 distinct targets. DFA recovered 278 calls in its regular view, mainline recovered zero, Hex-Rays recovered 647, and Ghidra recovered 738. In the broader 1,362-call integer set, DFA, Hex-Rays, and Ghidra recovered 518, 1,007, and 1,174. Their equal-weight target scores were 34.48%, 78.07%, and 91.62%. Of 259 independently known constants, 132 matched in DFA, one was unresolved, and 126 were absent from complete calls. Hex-Rays matched 211 and Ghidra matched 205. The complete rendered calls had zero confirmed target, count, order, or constant errors. Named C++ template targets accounted for most of the coverage loss.

严格集 584 个未完整恢复的调用包括 281 个裸调用、128 个快照、76 个物理标注和 99 个未归属页内调用。99 个在原主线也无法归属。逐行页锚点与机器码复核发现，18 个可归于普通正文的条件折叠，保留封存主分并追加此归属局限。75 个只从验证的 GCC 异常入口可达。其中 73 个可由 `handlers` 给出的入口用 `function-asm` 读出 E8，全部 75 个可用 `asm` 精确核对。剩余 6 个进一步验证不可返回的标准运行库导入后，4 个只从 landing pad 可达，2 个普通路径受未解间接边限制。两项均可在异常视图读到，全部 6 个都保留原址指令。异常视图保持独立于普通函数正文。 [GCC libstdc++ exception helper declarations](https://gcc.gnu.org/onlinedocs/gcc-12.3.0/libstdc%2B%2B/api/a00683_source.html)

The 584 incomplete strict results included 281 raw calls, 128 snapshots, 76 physical annotations, and 99 calls unattributed in the ordinary body. Mainline also missed those 99. Per-row pagination and machine-code provenance uniquely identify 18 of them in folded conditions. The sealed score remains fixed and the attribution limitation is recorded separately. Another 75 are reachable only from verified GCC exception entry points. `handlers` followed by `function-asm` exposes 73, and `asm` shows all 75 at their exact addresses. Checking the runtime's nonreturning imports showed that four of the remaining six also require a landing pad. The other two have unresolved indirect edges in normal flow and remain visible through the exception view. All six retain their exact instructions. The exception view stays separate from the ordinary function body. [GCC libstdc++ exception helper declarations](https://gcc.gnu.org/onlinedocs/gcc-12.3.0/libstdc%2B%2B/api/a00683_source.html)

### 真实程序回归 / Real-program regression

17 个 PE 和 13 个 ELF 共 269,562 条真实 `explain` 输入。两个 Release 使用同样的输入哈希、顺序来源、256 行预算、CPU 模式和四个并行会话，各用独立空缓存。总墙钟时间 19.028→22.690 s，并发批处理的查询 p95 为 670.7→859.1 μs。PE p95 为 674.0→865.6 μs，ELF 为 632.2→781.9 μs。该批处理延迟与上面的普通串行首访、同一会话热查是独立测量。

The real-program regression ran 269,562 `explain` queries across 17 PE and 13 ELF inputs. Both Releases used identical input hashes, query order, 256-row budgets, CPU mode, and four concurrent sessions, each starting with an independent empty cache. Wall time was 19.028→22.690 s and the concurrent query p95 was 670.7→859.1 μs. PE p95 was 674.0→865.6 μs and ELF p95 was 632.2→781.9 μs. The batch latency is measured separately from the serial first visits and same-session warm queries above.

错误、空正文和不完整控制流均无新增。新增 69 个触达页宽上限的 PE 页，8 个原有限额消失。将新增的 69 项逐条使用 `next` 读完，与同一普通视图 4096 行查询逐行一致，最多两页。带 inline assembly 标记的结果新增 99、消除 24,884。整页汇编新增 4、消除 5。四项新增均为 ELF 短函数。三项 GLib 混合伪代码退到整页汇编，各多 3–4 token。另一项 libstdc++ 缩短 6 token，代价是失去两个范围条件的结构化展示。

There were zero new errors, empty bodies, or partial-control-flow scopes. Sixty-nine PE views reached the row limit for the first time, and eight prior limits disappeared. Every newly limited result agreed with the corresponding 4,096-row ordinary view when read using `next`, requiring at most two pages. The inline-assembly marker appeared on 99 new pages and disappeared from 24,884. Four pages switched to full assembly and five left it. All four new full-assembly views were short ELF routines. Three GLib mixed bodies moved to full assembly and added three to four tokens each. The libstdc++ case saved six tokens and lost the structured representation of two range checks.

正文从 139,754,533 增至 141,035,631 token，增加 0.917%。逐片段归因显示 `[in]` 注释增加约 151 万 token，寄存器快照减少约 87 万，地址标注净增约 13 万，独立搬运增加约 44 万，完整调用中单寄存器位置增加约 62 万、字面量约 10 万、其他表达式约 28 万。片段的 BPE 边界与整页不同，一条语句可以含多个类别。完整正文差额按每页精确计数，片段数用于定位成本。实参值的正确性用独立 DWARF 集核验。

Body length increased 0.917%, from 139,754,533 to 141,035,631 tokens. Fragment-level attribution estimates 1.51 million more `[in]` tokens, 865,000 fewer register-snapshot tokens, 128,000 more target-address tokens, and 437,000 more standalone move tokens. Complete calls added around 623,000 tokens for register arguments, 102,000 for literals, and 277,000 for other expressions. Whole-page BPE boundaries can differ from fragment boundaries, and one statement can contain several categories. The corpus delta uses exact whole-body counts. Independent DWARF evidence establishes the argument-value accuracy measured above.

SQLite FTS 的 `call sqlite3Fts3GetVarint32 [rsi=rsp+108,rdi=rbx]` 显示为 `sqlite3Fts3GetVarint32(rbx,rsp+108)`，同页 2046→1990 token。一个 Node.js 清理过程中的 63 个调用都有相同析构目标和不同对象偏移，重复打印完整限定名和地址使正文 1179→1863 token。二者都能经机器调用核验，分别展示了参数顺序改进和重复标注的成本。

In SQLite FTS, `call sqlite3Fts3GetVarint32 [rsi=rsp+108,rdi=rbx]` becomes `sqlite3Fts3GetVarint32(rbx,rsp+108)`. Its page uses 1,990 tokens instead of 2,046. In a Node.js cleanup routine, 63 calls share the same destructor target and have distinct object offsets. Repeating the fully qualified name and address increased the page length from 1,179 to 1,863 tokens. Both cases can be checked against their corresponding machine calls.

## 第七次集成 / Seventh integration

开发集严格命中持平，宽整数增加 1 个。目标等权为 63.25%，第六次为 63.50%。匿名目标增加 1 项，具名减少 1 项。已经显示的 2 个正确常量退回到寄存器快照，在原机器地址仍能读到两个零。另有 204 个快照、51 个物理输入标注、184 个裸调用和 2 个未归属表示。成对普通首访 p95 为 669.5→658.1 μs，同会话热查 p95 为 37.6→45.2 μs。相对干净主线，首访为 565.6→674.2 μs，热查为 29.3→48.4 μs。新会话复跑与逆序的正文一致。

The development strict score held steady and the broader integer set gained one match. Equal-weight target accuracy was 63.25%, compared with 63.50% in the sixth snapshot. Anonymous targets gained one strict match and named targets lost one. Two formerly verified constants moved out of the complete invocation into a register snapshot that still shows both zeros at the original call address. Other strict results comprised 204 snapshots, 51 physical annotations, 184 raw calls, and two unattributed calls. Paired first-visit p95 was 669.5→658.1 μs and same-session warm p95 was 37.6→45.2 μs. Against clean mainline, first-visit p95 was 565.6→674.2 μs and warm p95 was 29.3→48.4 μs. Fresh and reverse-order sessions produced identical bodies.

在已揭封的第一组上，独立记录第七次为 483/862 严格、790/1362 宽整数、45.33% 目标等权。原封存成绩继续保留，供区分第一次盲测与揭封后迭代。模板目标由 20/359 增为 219/359，19 个独立目标贡献 199 个新增严格命中。12 个新增调用带已知字面常量，20 个常量槽全部匹配。另有 51 个槽带简单寄存器来源，31 个表达式直接显示相同来源。220 个槽没有直接的独立值证据，保留未核状态。整体严格常量从 132 增为 152，原 132 个正确常量全部保留。新显示的一个带运算符名调用有正确的目标与参数，但未被原评分器正则识别，记作额外展示复核。没有从扩展 ABI 层确认新增错数或错值。

The previously revealed holdout scored 483/862 strict and 790/1,362 broader integer matches, with a 45.33% equal-weight target score. The original seal preserves the first blind result separately from post-reveal iteration. Template targets improved from 20/359 to 219/359. The 199 newly matched sites cover 19 targets. Twelve of those sites had independently known literals, and all 20 literal slots matched. There were 51 slots with simple register provenance. The body directly names the same source register in 31. Another 220 slots lack direct independent value evidence. Across the revealed set, the number of verified constants grew from 132 to 152 and retained all 132 prior matches. One new operator-named invocation displays the correct target and arguments, which a separate manual check attributed to its E8. The sealed parser misses the punctuation in its name. Additional ABI strata yielded no confirmed new count or value errors.

第七次 Windows 56/56、WSL 55/55。WSL 使用 49 项 D 盘常规 CTest 与 6 项经 `tmpfs` 夹具的同命令测试，GPU on 实际通过。768 条体验样本中，10 项整页汇编恢复混合伪代码，没有新增错误、截断或不完整控制流。正文从 384,565 降至 381,300 token，首访 p95 从 1,184.0 到 1,142.4 μs，整批墙钟时间从 0.620 到 0.628 s。四个已识别的 ELF 整页退回均恢复混合伪代码。Node.js 的 63 个析构保留 63 个目标地址，正文由 1863 降为 1243 token。

The seventh build passed all 56 Windows and 55 WSL CTests. WSL used 49 normal workspace tests and six unchanged commands with `tmpfs` fixtures. The GPU-enabled test passed. In the 768-query experience sample, 10 full-assembly pages recovered mixed pseudo-C, with zero new errors, truncations, or partial control flow. Body length fell from 384,565 to 381,300 tokens, first-visit p95 fell from 1,184.0 to 1,142.4 μs, and batch wall time moved from 0.620 to 0.628 s. All four identified ELF full-page regressions recovered their mixed pseudo-C views. The Node.js example retains all 63 destructor target addresses and uses 1,243 tokens instead of 1,863.

## 第八次集成 / Eighth integration

第八次开发集严格和宽整数各增加 1 个调用，常量保持 601/812，目标等权 63.56%。在已揭封的第一组，严格为 567/862、宽整数为 901/1362、目标等权为 56.55%。相对第七次严格增加 84 个。单独停用尾部范围准入，使用同 ABI 重链版本，与 Release 在相同 63 个已揭封调用对照，确认其中 54 个完整调用来自这项准入。63 个部分范围提示和 `function-asm` 的 E8 位置与目标均一致。其余 30 个新增来自同地址生命周期变体，在 62 个 C1/C2 中恢复 29 个，在 13 个 D1/D2 中恢复 1 个。

The eighth snapshot added one development match in each integer set, retained 601/812 verified constants, and scored 63.56% with equal target weights. The previously revealed holdout scored 567/862 strict and 901/1,362 broader integer matches, with 56.55% equal-weight target accuracy. It added 84 strict calls over the seventh snapshot. A same-ABI relink with only the padded-extent admission disabled isolates that rule's effect on 63 previously examined calls. The Release gained 54 complete expressions with the rule enabled. The partial-scope captions and `function-asm` E8 instructions remained identical on all 63. The other 30 gains came from same-address lifetime variants, yielding 29 of the 62 C1/C2 calls and one of the 13 D1/D2 calls.

剩余 45 个同地址变体调用中，37 个被调控制流未闭合、6 个调用方有额外的寄存器准备、1 个观察到的位置数与完整变体不一致、1 个调用方范围未闭合。自制 GCC 正例在同一机器入口导出 C1/C2 和 D1/D2，普通输出取得对象位置和两个独立常量。虚基负例的完整与基类析构使用不同入口，基类调用前 RDX 明确装载真实 VTT 地址，输出保留该状态和原直接调用。 [Itanium C++ ABI construction virtual tables](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#vtt)

Among the remaining 45 same-address variant calls, 37 targets have open control flow, six sites have additional caller preparation, one target's observed position count differs from the complete variant, and one caller has open control flow. An independent GCC fixture exports C1/C2 and D1/D2 at shared addresses and recovers the object position and two verified constants. A virtual-base fixture places the complete and base destructors at different addresses. RDX receives the actual VTT address before the base destructor call, and the body preserves that state and the original direct call. [Itanium C++ ABI construction virtual tables](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#vtt)

已揭封严格常量 189/259 匹配，34 个显示 ABI 寄存器，36 个未呈现在完整调用。独立复核发现 34 个寄存器均在实际 E8 前获得与 DWARF 相同的立即数，写入已在普通正文原地址显示。31 个属于此次尾部准入，3 个此前已显示完整调用。34 项都在部分范围内，现有全函数常量分析因此不给出字面值。原第八次 Windows 55/56、WSL 54/55。两端的同一个 `native_callsite` 负例暴露了仅消费对象寄存器低 32 位时误显示生命周期完整调用。GPU 项实际通过。

The revealed strict set matched 189 of 259 constants. Thirty-four arguments display the ABI register and 36 are absent from complete calls. Independent instruction checks found the matching immediate and the original setter visible at its own address in all 34 register cases. Thirty-one came from the new padded-extent admission and three already had complete calls in the preceding snapshot. All 34 callers have partial scope, which blocks the existing whole-function constant analysis. The original eighth build passed 55/56 Windows and 54/55 WSL CTests. Both platforms failed the same `native_callsite` negative case, which exposed a spurious complete lifetime invocation when the callee consumes only the low 32 bits of the object register. The GPU tests passed.

## 第九次集成 / Ninth integration

开发集三库的严格结果依次为 109/139、136/226 和 860/1180，宽整数为 126/185、145/404 和 1421/2025。目标等权 63.56%。首次已揭封组的第九次严格与宽整数结果为 567/862、901/1362，目标等权 56.55%。63 个尾部对照中的既有调用范围仍保留。34 个原本仅显示寄存器的常量现在可逐条确认，同构建单独关闭局部值证明时全部恢复为原寄存器表达，参数数、机器 E8 和原写入指令一致。常量按独立 DWARF 记录逐槽核对。首次已揭封组第九次可核常量为 223/259，36 个未展示。

Strict development scores were 109/139, 136/226, and 860/1,180. Broader integer scores were 126/185, 145/404, and 1,421/2,025. Equal target weighting yielded 63.56%. The ninth post-reveal run on the first holdout scored 567/862 strict and 901/1,362 broader integer calls, with 56.55% equal-weight target accuracy. The 63 padded-extent cases retained their existing scope. The 34 operands previously shown as registers became independently verified constants. Disabling only the local value proof in a same-build relink restored all 34 register expressions, preserving arity, E8 addresses, and the writes in the assembly view. The strict first-holdout result contains 223/259 verified constants and 36 operands absent from complete calls.

第九次 Windows 56/56 和 WSL 55/55，包含失败恢复的生命周期低 32 位负例、局部实参和 DWARF 部分索引冲突。工作区实际的 Linux Release 与通过的归档二进制 SHA-256 相同。工作区 Windows Release 与归档的 `.text`、`.pdata` 和 `.reloc` 一致，并在原构建入口独立通过 56/56。

The ninth snapshot passed 56/56 Windows and 55/55 WSL tests, including the earlier low-32-bit object-pointer failure, local arguments, and the conflict test with a partial DWARF index. The workspace Linux Release has the same SHA-256 as the tested archived binary. The workspace Windows Release has identical `.text`, `.pdata`, and `.reloc` sections to the archive and passed all 56 tests from the normal build directory.

### 第二轮封存与评分修订 / Second sealed run and scoring revision

第二组在第九次引擎冻结前封存五个不同项目的七个 x64 PE DLL。标准输入有 3784 个元数据入口，与去导出名变形共有 3293 个 `.pdata` 入口。配对中的所有映射节以及展开范围一致。固定证据核对 2561 个严格整数调用、3182 个宽整数调用和 1688 个严格常量槽。两种有名入口序列取得相同结果。去名变形用相同共同入口和调用分母。

The second set sealed seven x64 PE DLLs from five independent projects before freezing the ninth engine. The standard inputs supply 3,784 metadata entries. The named and export-disabled controls share 3,293 `.pdata` entries, all mapped sections, and the same unwind ranges. Fixed compiler evidence verifies 2,561 strict integer calls, 3,182 broader integer calls, and 1,688 strict constant slots. The two named entry sequences produced the same scores. The export-disabled variant uses the same common entries and call denominators.

最初的可见调用提取只认带数字地址的有序或机器调用，因此漏掉了普通正文里只有公开导出名的合法调用。修订使用分析输入唯一公开导出名，并逐行分页验证该行唯一 E8 的真实目标。它既不添加参数也不提升快照为完整伪调用。历史开发和已揭封第一组的结果没有变化，已有 Hex-Rays 和 Ghidra 记录按原地址和显示方法复验一致。第二组的去名输出在三个版本上逐字节一致。完整原始首次结果、原脚本方法和修订后的结果独立保留。

The original extractor recognized visible calls with explicit numeric targets and missed ordinary calls containing only the public export name. The revised extractor matches an exact unique export from the input and verifies the paged row against its unique machine E8 and target. It preserves the argument list and the distinction between snapshots and complete invocations. Historical development and first-holdout results stayed the same. The saved Hex-Rays and Ghidra records reproduced their earlier scores using the same C display and machine addresses. The export-disabled records were byte-identical across all three replays. The original method, first-run records, and revised results remain independent archive entries.

| 标准有名输入 / Standard named input | 初次严格 / Original strict | 修订严格 / Revised strict | 修订宽整数 / Revised broader integer | 修订常量 / Revised constants |
|---|---:|---:|---:|---:|
| `8138f75` | 0/2561 | 0/2561 | 0/3182 | 0/1688 |
| 第六次 / Sixth | 152/2561 | 349/2561 | 488/3182 | 23/1688 |
| 第九次 / Ninth | 301/2561 | 498/2561 | 711/3182 | 37/1688 |

第九标准输入修订后的项目等权和目标等权分别为 46.67% 和 49.27%。第六次为 39.41% 和 32.60%。在去导出名变形下，两版本均为 374/2561 严格、42.13% 项目等权、31.52% 目标等权和 31/1688 常量。修订后第九次的有名输入新增 149 个严格命中，分布于 42 个目标，单个目标最多增加 20 个。最大重复目标仍没有完整恢复。1529 个位置中，1528 个有同块附近的全部寄存器准备。目标本身是短缓冲区操作，疑点在经子调用的证据闭合。双口径中的少参项保留在表中，其中四个实测调用将选项位检查移到调用者，另一个原型选项未被目标消费。没有独立证据表明这些调用丢失了实际机器实参位置。

The revised ninth named result scored 46.67% with equal project weights and 49.27% with equal target weights. The sixth snapshot scored 39.41% and 32.60% respectively. With exports disabled, both revisions scored 374/2,561 strict, 42.13% by project, 31.52% by target, and 31/1,688 constants. The revised named comparison gained 149 strict calls across 42 targets. The largest single-target gain was 20. The highest-frequency target still has no complete calls. Of 1,529 sites targeting it, 1,528 show nearby writes to all expected registers. The callee is a short buffer routine and transitive calls limit the available evidence. The under-arity observations remain in their original categories. Four sites hoist an option-bit test into the caller, and the remaining site reaches a function that ignores a declared option. The examined machine calls contain the physical input positions present in the display.

### 最终真实程序复跑 / Final real-program run

30 个输入的 269,562 条查询使用相同编号、可复核输入哈希、256 行预算、CPU 和各自新建缓存。四个并发会话的总墙钟时间 18.69→24.62 s，查询 p95 649.8→923.4 μs。PE p95 653.0→943.8 μs，ELF 618.5→665.7 μs。PE 中 257–1024 字节的 71,291 条请求，是按各请求耗时之和计算的最大贡献组。三开发库普通串行首访 p95 583.1→672.8 μs，热查 56.7→33.2 μs。768 条独立普通首访的正反两轮墙钟时间分别是 0.552→0.613 s 和 0.554→0.617 s。

The 269,562 queries on 30 inputs used identical addresses and input hashes, 256-row budgets, CPU mode, and separate fresh caches. Four-session wall time was 18.69→24.62 s and query p95 was 649.8→923.4 μs. PE p95 was 653.0→943.8 μs and ELF p95 was 618.5→665.7 μs. The 71,291 PE requests for 257–1,024-byte functions contributed the most added per-query time. On the three development libraries, ordinary serial first-visit p95 was 583.1→672.8 μs and warm p95 was 56.7→33.2 μs. Independent ordinary visits to 768 real functions took 0.552→0.613 s and 0.554→0.617 s with the order reversed.

正文 139,754,533→139,555,409 token。整页汇编少了 1010 个且无新增，错误、空正文和控制流部分范围标记无新增。达到初始页宽的查询新增 69、减少 10。69 项用 `next` 逐页读完后都与 4096 行普通视图一致。第六次 24,884 处 inline assembly 标记消失的复核发现，421 条正文完全相同，4 条转为整页汇编。按 PE/ELF 与函数大小分层抽样 61 条，25 条改变调用组织或出现有序调用，28 条只是裸调用或快照增加物理输入标注，6 条仅变 scope，2 条成为整页汇编。61 条的 `function-asm` 地址与指令完全相同。标记计数用于描述显示范围。

Body length was 139,754,533→139,555,409 tokens. Full assembly disappeared on 1,010 pages and none entered that scope. No new errors, empty bodies, or partial-control-flow flags appeared. Sixty-nine additional results hit the first-page limit, and 10 stopped hitting it. All 69 agreed with the large-page ordinary view after reading sequentially with `next`. Auditing the sixth build's 24,884 disappeared inline-assembly markers found 421 identical bodies and four full-assembly transitions. A 61-query sample stratified by PE/ELF and function size found 25 call-expression rewrites, 28 added physical annotations on raw calls or snapshots, six scope-only changes, and two full-assembly transitions. All 61 `function-asm` instruction sequences and addresses matched. The marker counts describe display scope.

## 第十次集成 / Tenth integration

第十版 `0892ace` 从封存源代码独立构建 Windows Release。该构建与同源开发构建的 `.text`、`.pdata` 和 `.reloc` 字节一致。验收沿用普通 `explain`、既定 PE 入口顺序和独立真值。保存了 15,414 个普通页的行地址与内容指纹，并核对真值分母之外的完整调用与部分物理证据。

The Windows Release for `0892ace` was built independently from the frozen source. Its `.text`, `.pdata`, and `.reloc` bytes match the other build from the same source. Evaluation used ordinary `explain`, the established PE entry order, and the same independent ground truth. It preserved address and content digests for 15,414 ordinary pages and audited complete calls and partial input evidence outside the scoring denominator.

| 组别 / Group | 严格 / Strict | 宽整数 / Wide integer | 目标等权 / Equal target weight | 可核常量 / Verified constants |
|---|---:|---:|---:|---:|
| 开发 / Development | 1128/1545 | 1724/2614 | 65.76% | 609/812 |
| 第一组揭封后对照 / First post-reveal comparison | 601/862 | 946/1362 | 61.53% | 224/259 |
| 第二组带名 / Second paired with exports | 523/2561 | 738/3182 | 52.03% | 37/1688 |
| 第二组去名 / Second paired with exports disabled | 445/2561 | 614/3182 | 36.75% | 33/1688 |

相对第九版，新增严格命中分别来自开发的 13 个目标、第一组的 11 个目标、第二组带名的 7 个目标及去名的 13 个目标。调用分别增加 23、34、25 和 71 条。该对照保留之前已得分的严格及宽整数调用，未新增可证的参数数、位置次序或常量错误。开发集 TinyXML-2、pugixml 和 Dear ImGui 的严格结果为 119/139、136/226、873/1180。各库对应的 Hex-Rays 结果是 64、226、937，Ghidra 是 131、226、1034。

Compared with the ninth integration, strict gains covered 13 distinct targets in development, 11 in the first post-reveal set, seven in the second set with exports, and 13 with exports disabled. The gains at call sites were 23, 34, 25, and 71 respectively. The comparison retained previously scored strict and wide integer calls and recorded no newly proven count, slot-order, or constant errors. The development strict results were 119/139 for TinyXML-2, 136/226 for pugixml, and 873/1180 for Dear ImGui. The corresponding Hex-Rays counts were 64, 226, and 937. Ghidra counted 131, 226, and 1,034.

隔离的 GNU 分配与释放对照曾引入 24 处完整显示退化。普通控制流误接入了真实异常清理块。按已核实导入契约修正普通后继后，24 处恢复且异常清理路径仍可独立分析。另两处真实 `r8d=6` 的绑定提示先因同一函数内的字面量额度耗尽而消失，已通过局部回查恢复。该调用方其余 113 条完整表达的 E8、目标、参数数和表达逐项相同。

The isolated GNU allocation and deallocation comparison initially regressed 24 complete call displays. Its normal control flow erroneously reached genuine exception cleanup. Correcting the normal successor using the verified import contract restored all 24 while preserving separate access to the exception paths. Two input annotations for proven `r8d=6` values were lost after the per-function literal budget was exhausted. Local recovery restored both. The other 113 complete calls in that caller retained the same E8, target, argument count, and expression.

另有四处从完整输出退回两处快照和两处裸调用。它们对应同一按值返回非平凡对象的自由一元运算符。机器 RCX 承载并写入返回对象，RDX 承载唯一源码实参。旧显示把返回存储当成第二个普通源码实参。上述四处纠错与前面的 24 处恢复及两条物理提示分别记载。

Four further full displays became two snapshots and two raw calls. All call the same unary free operator returning a nontrivial object by value. RCX holds the destination used to construct the result, and RDX holds the sole source argument. The old displays represented the result buffer as a second ordinary source argument. These four corrections are recorded separately from the 24 restorations and the two recovered physical annotations.

第一组首次封存成绩仍为 278/862。第二组首次普通评分为 301/2561，同引擎采用补充 PE 唯一导出名归属后为 498/2561。本节的第十数据来自揭封后的对照，第二组使用相同的补充归属方法。方法变化与引擎变化分别保留在原始记录中。第三组保持封存。此前 269,562 条查询的性能数据对应第九版。

The first sealed score remains 278/862. The second sealed run scored 301/2561 with the original attribution. The supplemental unique PE export attribution scored the same engine output at 498/2561. The tenth figures here are post-reveal comparisons and use the same supplemental attribution for the second corpus. Original records distinguish changes in attribution from changes in the engine. The third corpus remains sealed. The preceding performance results for 269,562 queries are for the ninth integration.

## 第十一次集成 / Eleventh integration

第十一版 `501de6c` 对第十版的三个开发库和前两组已揭封输入，15,405 条普通查询的正文与机器调用归属逐字一致，15,414 个分页指纹一致。Windows 56/56，WSL 55/55。WSL 的 49 项使用 D:，另外六项仅把短期夹具放在已核实的 tmpfs，所有正式结果在 D:。GPU 查询在两边都选择 OpenCL 报告的 NVIDIA GeForce RTX 5060 Ti，并观测到搜索内核派发。关闭 GPU 时命中相同。设备驱动为 595.95，WSL 使用 POCL CUDA。

For `501de6c`, the three development libraries and the first two post-reveal sets produced the same body and machine-call associations in all 15,405 ordinary queries, and all 15,414 page digests matched the tenth integration. Windows passed 56/56 tests and WSL passed 55/55. WSL ran 49 tests on D: and used verified tmpfs for short-lived fixtures in six tests. All retained results stayed on D:. The forced OpenCL query selected an NVIDIA GeForce RTX 5060 Ti and dispatched a search kernel on both platforms. Both returned the same hit with GPU disabled. The driver version was 595.95. WSL used POCL's CUDA backend.

第十一版开发组、第一组、第二组带名和第二组去名的项目等权严格准确率分别为 73.26%、71.25%、48.22% 和 45.61%。这些分别是开发和揭封后对照。第三组首次封存输入使用 Windows x64 安装的 GCC 15.2 与 `-O1`，覆盖四个项目、五个 DLL，另有一个同源 `-O3` 对照。主组有 2,713 个严格位点、681 个不同目标及 1,091 个已知常量。最大单一目标占 89 个位点。带名及去名 DLL 全部映射节一致，去名变体仅关闭 PE 导出目录。分析输入由 PE 元数据确定。

Giving each project equal weight, the eleventh strict rates were 73.26% on development, 71.25% on the first post-reveal set, and 48.22% and 45.61% on the second post-reveal set with and without exports. The third set's first sealed input covered four projects and five Windows x64 DLLs built with GCC 15.2 at `-O1`, plus a same-source `-O3` control. The primary set had 2,713 strict call sites, 681 distinct targets, and 1,091 known constant slots. Its largest target contributed 89 call sites. The paired DLLs have identical mapped sections, with the export directory disabled in one variant. PE metadata determines each query list.

| 第三组首轮范围 / Third first-run scope | 严格 / Strict | 宽整数 / Wide integer | 目标等权 / Equal target weight | 项目等权 / Equal project weight | 常量 / Verified constants |
|---|---:|---:|---:|---:|---:|
| O1 带名，原机器归属 / O1 named, original attribution | 797/2713 | 1084/3781 | 26.48% | 25.73% | 334/1091 |
| O1 带名，唯一导出归属 / O1 named, unique export attribution | 871/2713 | 1180/3781 | 28.04% | 29.29% | 378/1091 |
| O1 去名，同代码 / O1 export-disabled, same code | 862/2713 | 1150/3781 | 26.99% | 28.99% | 378/1091 |
| O3 带名，原机器归属 / O3 named, original attribution | 70/417 | 97/586 | 21.66% | 16.79% | 23/186 |
| O3 带名，唯一导出归属 / O3 named, unique export attribution | 96/417 | 123/586 | 28.73% | 23.02% | 47/186 |
| O3 去名，同代码 / O3 export-disabled, same code | 98/417 | 125/586 | 28.97% | 23.50% | 49/186 |

共同入口带名结果与普通入口带名相同。`8138f75` 在第三组各形态没有完整命中。第九版在相同的补充归属下 O1 带名为 737，去名为 728，第十一版两边均增加 134 个严格命中。O3 两形态和第九版相同。O1 的 504 个带名目标至少漏一处。按每个未全中目标的主要失败形态计，355 个以快照为主，102 个以裸调用为主，41 个未见目标为主。

The full and common named queries produced identical scores. `8138f75` had no complete matches in the third set. Using the same supplemental attribution, the ninth version scored 737 named and 728 export-disabled O1 sites. The eleventh gained 134 strict matches in each case. Both O3 variants matched the ninth run. Among the 504 named O1 targets with at least one missed strict site, 355 primarily showed snapshots, 102 primarily showed raw calls, and 41 primarily had no attributable call display.

保留第三组首次原分。第三 O1 的 15 个严格多参和 7 个宽整数多参来自变参子调用的 home 寄存器保存被传播成父函数输入。另一个宽整数和四个类型混合的多参来自低字节写后被掩掉的寄存器高位。这两种情况共 27 个错误的机器槽断言，第九和第十一均出现。另一个严格少参是明确未使用的源码回调上下文。六个 24 字节按值返回的目标显示了可核实的物理返回缓冲槽，却在具名普通实参列表中缺少返回存储标识。第三组首次报告单列这些情况，后续修正另记。

The third set's first scores are preserved. In O1, 15 strict and seven additional wide integer sites overcounted inputs after propagating the nested variadic callee's home-register stores. One more wide integer site and four mixed-type sites overcounted an entry register whose low byte was overwritten and whose remaining bits were masked out. These are 27 erroneous physical slot claims in both the ninth and eleventh versions. A separate strict undercount concerns an explicitly unused callback context. Six calls returning a 24-byte object by value displayed the verifiable physical result pointer in an ordinary named argument list without marking its role. The first report records these cases separately from later corrections.

## 第十二次集成 / Twelfth integration

`76b7f58` 对原有三组封存输入只作为揭封后复测。Windows 实际发布路径全套 56/56，WSL 55/55，包括六个已证 tmpfs 的短期夹具测试。WSL 实际发布路径与冻结成品的 SHA-256 相同。Windows 单独链接，两份 `.text`、`.pdata`、`.reloc` 完全一致。两平台独立搜索均在 NVIDIA GeForce RTX 5060 Ti 真实派发一次，GPU 关闭得到相同命中。

`76b7f58` used the three previously sealed sets for follow-up measurements. The actual Windows release passed 56/56 tests. WSL passed 55/55, with six tests using verified tmpfs for short-lived fixtures. The WSL workspace binary and frozen binary had the same SHA-256. The separate Windows links produced identical `.text`, `.pdata`, and `.reloc` sections. The independent search dispatched on the NVIDIA GeForce RTX 5060 Ti on both systems. With the GPU disabled, both returned the same hit.

| 第十一→第十二 / Eleventh to twelfth | 严格 / Strict | 宽整数 / Wide integer | 目标等权 / Target equal | 项目等权 / Project equal | 已核常量 / Known constants |
| --- | ---: | ---: | ---: | ---: | ---: |
| 开发 / Development | 1128→1111/1545 | 1724→1705/2614 | 65.76→63.43% | 73.26→72.99% | 609→600/812 |
| 第一留出 / First holdout | 601→576/862 | 946→920/1362 | 61.53→61.06% | 71.25→65.23% | 224→199/259 |
| 第二留出带名 / Second named | 523→519/2561 | 738→723/3182 | 52.03→50.58% | 48.22→42.92% | 37→35/1688 |
| 第二留出去名 / Second export-disabled | 445→443/2561 | 614→609/3182 | 36.75→36.13% | 45.61→40.40% | 33→31/1688 |
| 第三 O1 带名，唯一导出归属 / Third O1 named, unique export attribution | 871→808/2713 | 1180→1092/3781 | 28.04→25.77% | 29.29→26.08% | 378→368/1091 |
| 第三 O1 去名 / Third O1 export-disabled | 862→800/2713 | 1150→1072/3781 | 26.99→24.86% | 28.99→25.82% | 378→368/1091 |
| 第三 O3 带名，唯一导出归属 / Third O3 named, unique export attribution | 96→96/417 | 123→123/586 | 28.73→28.73% | 23.02→23.02% | 47→46/186 |
| 第三 O3 去名 / Third O3 export-disabled | 98→98/417 | 125→125/586 | 28.97→28.97% | 23.50→23.50% | 49→48/186 |

第三组 O1 在未补充具名归属的口径下为 797→735/2713。普通入口带名和共同入口带名结果相同。22 处变参 home 保存的虚增槽、6 处未注明的隐藏返回存储均改成物理快照，5 处高位掩码导致的多参改为两个正确的物理槽。明确未用回调上下文的一处从单槽有序调用改为裸调用。宽整数和其它能核对的类型分组没有新增已确认错数、错序或错值。

Under the original O1 attribution, the third named set changed from 797 to 735 out of 2,713. Full and common named entry lists had the same scores. The viewer now uses snapshots for the 22 false extra slots due to variadic home stores and for the six unmarked hidden result pointers. The five masked-high-bit cases now show the two verified physical inputs. The explicitly unused callback context went from a one-slot invocation to a raw call. The wider integer and other independently checkable strata showed no new confirmed arity, slot order, or value errors.

对比同一 E8 的旧有序实参，第一组 25 处只涉及一个不同目标。24 处具体表达继续显示在调用行，另一处断言行号位于前两行。第二组带名有 5 处原有序显示变为非完整、另 1 处恢复，4 处具体值继续同一行，另一处原来只有寄存器占位。第三 O1 带名的 63 处涉及 16 个目标，38 处完整值仍以物理槽在同一行，2 处保留具体值且原有寄存器占位，23 处原先只显示寄存器名。去名相应为 37、2、23 处。严格计分要求完整有序调用，依然可从快照读取的常量也会从严格常量栏移除。开发库实际变化集中在 ImGui 的 18 个降级，四个调用把原行内的真实实参挪到前面 2–9 行，均仍可见。

Comparing the same E8 calls, the first set lost 25 ordered renderings at one target. Twenty-four kept their concrete expressions on the call row. The remaining assertion's line number appeared two rows earlier. The second named set lost five ordered renderings and gained one. Four retained concrete values on the call row, and one previously printed register placeholders only. The third named O1 set lost 63 ordered renderings across 16 targets. Thirty-eight kept all values on the call row as physical inputs, two kept the concrete values alongside formerly implicit registers, and 23 had printed register names only. The export-disabled counts were 37, two, and 23. Strict constant scoring requires an ordered call, so readable constants in a snapshot can leave that column. ImGui accounted for 18 development downgrades. Four moved concrete inputs two to nine rows before the call, where they remained visible.

## 最终真实查询复测 / Final real-query comparison

同一台 Windows 11 26200、Core Ultra 9 275HX 24C/24T 机器上，原主线 `8138f75` 与最终 `76b7f58` 使用 17 个 PE 与 13 个 ELF，固定 269,562 条查询、256 行请求、四会话、CPU 路径和各自空缓存。正反序中同一版本的全部 30 份结果逐文件校验正文、请求次序、错误及页标志，全部一致。

On the same Windows 11 build 26200 system with a 24-core, 24-thread Core Ultra 9 275HX, `8138f75` and `76b7f58` used 17 PE and 13 ELF inputs, the same 269,562 queries and 256-row budgets, four sessions, CPU mode, and separate fresh caches. Each version's query order, bodies, error flags, and paging flags matched across launch orders for all 30 inputs.

| 测量 / Measurement | 原主线先跑 / Baseline first | 最终版先跑 / Candidate first |
|---|---:|---:|
| 四会话墙钟 / Four-session wall time | 19.047→20.984 s | 17.530→20.477 s |
| 所有请求历时累计 / Summed request durations | 62.324→71.718 s | 57.705→70.059 s |
| 全量 p95 / Batch p95 | 663.1→793.6 µs | 615.9→780.3 µs |
| PE p95 | 668.0→805.4 µs | 619.3→793.2 µs |
| ELF p95 | 600.9→654.8 µs | 573.9→628.0 µs |

768 个普通串行首次查询的墙钟分别为 0.577→0.626 s 和 0.555→0.633 s，p95 分别为 926.9→1245.8 µs 和 799.6→1173.5 µs。独立热查询各 1200 次，p50 为 20.8→21.4 µs，p95 为 63.2→64.9 µs。第九轮旧计时处在另一窗口，保留作历史数据。

For 768 ordinary serial first visits, wall time was 0.577→0.626 s and 0.555→0.633 s across the launch orders. The corresponding p95 values were 926.9→1,245.8 µs and 799.6→1,173.5 µs. In 1,200 independent warm queries per version, p50 was 20.8→21.4 µs and p95 was 63.2→64.9 µs. The ninth integration's timing came from a separate window.

| 正文变化 / Body changes | 原主线 / Baseline | 最终版 / Final | 新增 / Added | 解除 / Removed |
|---|---:|---:|---:|---:|
| `o200k_base` tokens | 139,754,533 | 139,931,074 | | |
| 整页汇编 / Full assembly | 2,278 | 1,268 | 0 | 1,010 |
| inline 汇编标记 / Inline assembly marker | 183,452 | 153,145 | 953 | 31,260 |
| 256 行限额 / 256-row limit | 15,512 | 15,543 | 58 | 27 |
| partial | 38,847 | 38,847 | 0 | 0 |
| 错误或空正文 / Errors or empty bodies | 0 | 0 | 0 | 0 |

新增的 953 个 inline 标记中，918 个原为整页汇编（PE 10、ELF 908），另 35 个原为 PE 伪 C。58 个新到限额的请求全部为 PE，普通和 compact 各用一次 `next`，均与对应长页一致。最长为 295 行。首个 compact 分页也与正式全量查询的捕获逐字一致。

Of the 953 added inline markers, 918 followed recovery from full assembly to pseudo-C, ten PE and 908 ELF. The remaining 35 belonged to existing PE pseudo-C bodies. Each of the 58 newly limited PE pages needed one `next` command in either session mode and matched its corresponding long request. The longest had 295 lines. The initial compact pages also matched the stored benchmark output verbatim.

在两版均完整可核对且正文变化的 95,547 个页面中，82,662 页从只见裸调用或寄存器快照，变为至少一个同数字目标的有序表达（PE 81,439、ELF 1,223）。12 页确定性抽查均有对应目标的真实 E8，8 页在该目标处只有一条 E8，4 页重复调用同一目标。这个指标描述页面呈现，实参数量和常量准确率仍以独立真值表为准。

Of 95,547 changed pages with complete comparable bodies, 82,662 went from raw calls or register snapshots to at least one ordered expression at the same numeric target, across 81,439 PE and 1,223 ELF pages. Twelve deterministic samples had a real E8 call to the selected target. Eight had one such site and four repeated the target. The measure describes page presentation. The independent truth tables measure arity and constant accuracy.

8 个反向页面均来自 Node.js，从第七次集成已出现。6 个不同的机器目标各有多个同址导出。兼容性保护阻止了旧顺序化用法。7 个调用的目标确实读入 RCX，3 个在新快照中保留原来的行内值，4 个从有序表达变成裸调用，实参可在邻近设置或入口透传看到。余下一处目标直接返回常量，机器体无输入读取。同址导出还包括实际声明带两个实参的虚函数，旧 `sub_T()` 无法表示所有源码声明。

All eight reverse pages came from Node.js and first changed in the seventh integration. Each of the six machine targets had multiple exports at its address. The compatibility check suppressed the old ordered rendering. Seven call sites reached targets that read RCX. Three retained their original values in snapshots. Four became raw calls with the input visible in neighboring setup or entry state. The last target returns a constant and reads no machine input. The same address also exports a virtual member declared with two parameters, so the old `sub_T()` could describe the machine read count only.

## 复现与范围 / Reproduction and scope

按手册固定输入版本、机器码、入口顺序和各工具 ABI，用普通 `explain` 收集用户可见正文，在独立 DWARF 载体上建立真值。引擎构建只需仓库正常依赖。用于评价的 Python 库、Hex-Rays 和 Ghidra 可独立安装。实际样本文件与本机原始输出保留在本地。 [评分工具手册](../../tools/native_call_benchmark/README.md)

Use the fixed input revisions, matching machine bytes, entry order, and ABI described in the guide. Collect user-visible text from ordinary `explain` and build the oracle from separate DWARF-bearing images. The engine builds with its regular repository dependencies. The evaluator's Python dependencies and the reference tools are optional installations. Local corpora and raw output remain in their original environment. [Benchmark guide](../../tools/native_call_benchmark/README.md)

这些准确率主要覆盖 MinGW GCC 的 Win64 直接调用，其中有名、去导出名、O1 和 O3 分别统计。MSVC 与 ELF 经独立回归。宽输入、真实栈参数、浮点或混合类型、变参、潜在隐藏参数和无法唯一归属的调用保留各自分层，常量表只计机器上能够独立确认的值。真实性、公平口径和结构能力应分别判断。

The accuracy measurements chiefly cover MinGW GCC direct calls on Win64, with named, export-disabled, O1, and O3 variants measured separately. MSVC and ELF have independent regression coverage. The evaluator reports the wider integer set, actual stack arguments, floating-point or mixed layouts, variadic calls, possible hidden inputs, and ambiguous attribution separately. Constant scores use values that can be independently verified at the machine call.
