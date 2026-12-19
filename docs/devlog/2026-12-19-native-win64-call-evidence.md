# Win64 调用参数、异常清理与递归分页

基线为 `ee7a6c4`。沿用[调用恢复的样本和评分口径](./2026-12-19-native-call-recovery.md)。输入程序只做静态分析，DFA 不需要安装 IDA 或 Ghidra。未修改基准脚本、筛选条件或评分规则。

## 漏答原因和改动

- 参考 Ghidra 反编译核心 `FuncCallSpecs::checkInputTrialUse` 的处理思路，将目标函数里见到的参数与某处调用方提供的证据分开。匿名函数把未动过的寄存器带到未知调用时，仅在外层调用点核实。要求前一个返回调用之后直线准备了所有已观察到的输入，拒绝多余槽位、栈写入、向量参数和可绕过赋值的控制流。缓存只记候选，不记某个调用方的结论。按 [Win64 调用约定](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170) 处理易失寄存器。检查汇合路径时先保留后续候选的预算，再用剩余额度继续检查当前调用。
- 对 Win64 的 XMM0 到 XMM3，分别记录每个 32 位部分是否还带有入口值。旧式 SSE 的半寄存器合并和标量复制只检查实际使用的部分。后续读取未覆盖的高位仍会阻止纯整数推断。常规 `lock` 整数读改写保留地址、输入和返回别名检查。曾尝试把所有原子更新视为构造返回对象，导致已恢复的调用退回汇编，已去掉这个推断。
- 依据模块和完整符号确认固定参数的 CRT 文件操作、标准异常构造函数与 [GCC libssp](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libssp/ssp.c) 的 `__stack_chk_fail`。Windows [断言处理允许用户选择继续](https://learn.microsoft.com/en-us/cpp/c-runtime-library/reference/assert-macro-assert-wassert?view=msvc-170)，`_assert` 和 `_wassert` 仅使用形参信息。
- 遇到直线抛出路径，复用现有异常表解析。仅当已识别的 GNU 异常处理函数给出唯一清理入口，保护范围精确对应一次调用，且入口紧跟抛出指令时，才重新分析这两条路径。清理路径从受保护调用处继承栈和非易失寄存器，清除正常返回值，并验证恢复展开的调用。保护区错位、清理路径返回或导入不符时保留原证据。
- 只对范围明确、精确命中函数入口且参数布局有编码支持的递归调用显示参数。不使用递归本身证明参数。折叠无依赖的寄存器赋值时保留实际 E8 地址，带读写依赖、可见标志或内存读取的赋值保留顺序。单独的 LEA 并入实参时携带已选中的窄串或宽串预览。

## 实测

严格集使用 DWARF 记录完整寄存器位置的整数或指针调用。能定位到机器调用，且目标地址和参数个数匹配，才计为完整答案。常量单独计分。每个目标等权指先计算每个二进制内各目标的命中率，再对这些命中率取均值。八库基准中的普通会话和精简会话得分相同。

| 精简会话 | 严格集 | 完整答案 | 每个目标等权 | 已知常量匹配 |
|---|---:|---:|---:|---:|
| 8 个库 | 2407 | 1915 → 1998 | 66.83% → 71.45% | 853 → 897 / 1071 |
| 13 个额外编译产物 | 5691 | 1466 → 1818 | 33.68% → 37.58% | 459 → 649 / 2965 |

- 八库严格集新增 83 处，原先正确的调用与常量都保留。较宽口径 3976 处中，完整答案从 2887 增至 3002。相同输入此前保存的 IDA 9.2 和 Ghidra 12.1 DEV 导出，严格集分别为 1874 和 2129，按目标等权为 78.02% 和 87.94%。DFA 的提升集中在部分高频目标。
- 额外样本严格集新增 356 处，评分回退 4 处。较宽口径 7549 处中，从 1987 增至 2452，新增 470 处，回退 5 处。回退均为 CivetWeb 的 `mg_response_header_add`。结构化分支的下一行地址小于本行地址，线性评分无法定位。独立从行地址解码到 `+0x9779`、`+0x97ea`、`+0x99c3`、`+0x14a34`、`+0x14a65`，逐一核实直接目标 `+0x959b` 与四个参数仍在，未改分。原有 LZ4 `+0x14270` 的四参显示成三参仍存在。两组严格集均未新增明确的参数数量错误或常量错值。
- 在三种工具都提供正文、且严格调用全部匹配的 496 个函数中，共 813 个调用点。按 `o200k_base` 计算归一化换行后的完整正文，DFA 精简版 356350 token，IDA 478986，Ghidra 447560。这里只比较输出长度，无法据此判断其他代码语义是否等价。

## 延迟和回归

- Windows x64，Core Ultra 9 275HX，Visual Studio 2026 Release。先用同一批二进制预热，关闭 GPU，各版本交替先后跑五轮，每库每轮新建会话。对 1122 个直接调用，统计 `calls direct`、`explain @N` 及必要的 `next` 命令和响应。每项与从头翻页的文字、坐标、范围及下一页比对。计时为会话管道往返，不含启动、分词或校验。
- 中间版本折叠自调用时遗漏了地址，ImGui `+0x71b03` 需要读 21 页。修复后五轮每次全部一页命中。任务总 token 从 441973 降到 441941，P95 token 从 927 降到 926。总时长中位数从 284.83 ms 到 289.75 ms，单任务 P95 的中位数从 0.7884 ms 到 0.8142 ms。此项未观察到加速。
- [30 个 PE 和 ELF 输入](./2026-12-19-native-scheduled-call-labels.md)每种模式各回放 269562 条 `explain rva:<入口> 256`。精简正文净减 129941 token，普通正文净减 130117 token。精简模式 21298 条变短、1810 条变长、480 条改写后等长。未新增错误或空正文。两种模式各减少 5 个需要续页的查询，分别新增 2 个和 1 个。8 个首行地址变化都来自 Cppcheck 的 `r8d=0` 合入第三实参。
- 首轮出现 35 个字符串预览减少的查询，修正了 33 个。另 2 个在 GDB 的下一页。逐项核对新增续页及字符串移动的 `next` 与显式偏移结果一致。56 项 CTest 和 11 项评分工具测试通过。

## 复测入口

按[调用基准说明](../../tools/native_call_benchmark/README.md)准备剥离后的 DLL、入口与独立 DWARF 记录。两个版本使用同一导出脚本并按 SHA-256 核对输入。测量多库时重复传入 `--pair`。

```powershell
$bench = 'tools/native_call_benchmark'
$exe = 'build/Release/dfa.exe'
$out = 'out/call-benchmark'
python "$bench/export_dfa_calls.py" $exe "$out/tinyxml2.dll" "$out/tinyxml2.entries" "$out/tinyxml2.compact.jsonl" --session-compact --unique-export-names
python "$bench/score.py" "$out/tinyxml2.truth.json" "$out/tinyxml2.compact.jsonl" dfa
python "$bench/measure_call_pages.py" $exe --pair "$out/tinyxml2.dll" "$out/tinyxml2.truth.json"
python -m unittest discover -s "$bench"
ctest --test-dir build -C Release --parallel 6 --output-on-failure
```
