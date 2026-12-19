# Win64 调用漏答与直接打开调用页

基线为 `6ec5a46be2c3bbde1cab39b593b8959c283350a0`。在 Win64 真实库上分别检查三件事，调用点能否找到，能否显示目标和有序参数，以及从列表点开它要读多少页。评分脚本和 DWARF 规则保持不变。所有输入只做静态分析。

## 改动

- 从同一会话的直接调用或调用引用列表进入 `explain @N`，按实际 E8 地址和已核实的函数范围定位。条件合并、递归、同目标多次调用、4096 条指令窗口之间的分页各有测试。不能唯一对应到正文行时保留原来的打开方式。省去中间页的传输，跨窗口时仍须计算此前窗口占用的行数。
- 参考 Ghidra 12.1 DEV 中 `fspec.cc` 的 `FuncCallSpecs::checkInputTrialUse`，在 DFA 自有的寄存器跟踪中分开检查参数候选和调用点实际准备。核实编码宽度、完整转发、额外槽、返回存储和未知路径。区分退出进程与[抛出 C++ 异常](https://itanium-cxx-abi.github.io/cxx-abi/abi-eh.html)。只在外层 Win64 分析未确定布局的部分情形重试一次，检查受保护的跳表分支及其所有入口。早期尝试直接替换原分析曾损失 29 个已有答案，最终保留首次已成功的结果。
- 在有 GNU 异常表的函数末尾补充 `EH` 行。仅处理正常路径中确有受保护调用的区间，独立解码清理或捕获入口的并集，最多 64 个区间、512 条指令。与正常路径汇合的调用不重复列出。拒绝指令重叠和不完整的清理图。精简会话跳过导入跳板和缺少输入证据的调用。相邻的地址生成、寄存器复制和栈读取能给出 RCX 来源，另一条路径可以绕过赋值时不带入该值。不能排除隐藏返回存储时只列物理输入。

## 复测方法

Windows x64，Core Ultra 9 275HX，Visual Studio 2026 Release。两版用相同的输入和命令，调用测量关闭 GPU。按[比较工具说明](../../tools/native_call_benchmark/README.md)准备剥离的 DLL、入口和独立 DWARF 记录，用同一份当前导出脚本分别调用两版可执行文件。普通会话去掉 `--session-compact`。使用已检查过的同批样本，按二进制 SHA-256 配对。IDA 9.2 和 Ghidra 12.1 DEV 使用之前保存的同输入导出。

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

## 调用恢复

严格集要求 1 至 4 个整数或指针参数，DWARF 记录所有预期寄存器。表中计入能定位到机器调用、目标和参数个数均吻合的项。常量值单独核对。寄存器来源、快照与原始 CALL 都不计入完整答案。

| 库 | 调用点 | DFA 基线 | DFA 本次 | IDA | Ghidra |
|---|---:|---:|---:|---:|---:|
| ImGui | 1180 | 855 | 923 | 937 | 1034 |
| pugixml | 226 | 136 | 177 | 226 | 226 |
| TinyXML-2 | 139 | 120 | 120 | 64 | 131 |
| Box2D | 138 | 89 | 89 | 93 | 129 |
| double-conversion | 34 | 26 | 26 | 28 | 32 |
| fmt | 83 | 30 | 58 | 33 | 53 |
| JsonCpp | 77 | 61 | 61 | 62 | 75 |
| yaml-cpp | 530 | 370 | 461 | 431 | 449 |
| 总计 | 2407 | 1687 | 1915 | 1874 | 2129 |
| 已知常量位置和值 | 1071 | 799 | 853 | 893 | 872 |
| 每个目标等权的平均命中率 | 492 个目标 | 62.6% | 66.8% | 78.0% | 87.9% |

精简与普通会话的严格集分数相同。未给出完整答案的 720 处降至 492 处，余下 247 处为原始转移，174 处为快照，68 处为物理输入，3 处评分器无法唯一归属。在允许部分位置记录缺失的 3976 处中，完整答案 2625 → 2887，逐条检查未丢失原先匹配的调用和已知常量。提取日志中的 405 个失败入口全部为非代码导出，分布在 `.rdata`、`.data` 和 `.bss`，两版一致。

- ImGui 的 `+0x302dd` 从寄存器快照变为 `DebugHookIdInfo(ebp,11,entry.rcx,u32(0))`。
- yaml-cpp 的 `+0x38a20` 对应异常路径的 `EH std::vector<...>::~vector(rcx)`。同一析构函数贡献 66 个新增答案，重复调用会放大总数。
- yaml-cpp 的 `+0x32070` 可见 `EH call +0x365c0` 及 `[in rcx=rbx]`。未断言函数签名。

另外 13 个编译产物覆盖 Catch2、cmark-gfm 及其扩展、KissFFT、LZ4、SFML 两个库、Google Benchmark、CivetWeb 的 C 和 C++ 库、两个优化级别的 mimalloc、libsndfile。精简会话严格集 5691 处，完整答案 1423 → 1466，无法定位 317 → 122，物理输入 88 → 253。43 个新增完整答案来自 Catch2、Benchmark 和 mimalloc。7549 个较宽口径调用未丢原先匹配的答案。LZ4 的 `+0x14270` 两版都把四参调用显示为三参，第四槽在此处沿用入口 R9，目标函数覆盖它之前没有读取。另一处调用准备了 R9，单凭这一点仍不能确认该 C 导出的声明。

## 到达答案的开销

对八个库重复传入 `--pair`。只选直接调用列表中目标唯一、地址和目标可由 DWARF 核对的调用。每个任务计入 `calls direct:rva:… 4096`、`explain @N` 和直到命中所需的 `next`。逐项与显式调用点 RVA 从头翻页的结果比对，含下一页、范围与坐标。计时为预读后的会话管道往返，不含启动、分词、验证与模型推理。每轮每库新建会话，两个版本交替先后，各跑五轮取中位数。

| 1122 个任务 | 基线 | 本次 |
|---|---:|---:|
| 第一页找到 | 395 | 1122 |
| 正文页数 | 9571 | 1122 |
| 请求与 JSON 的 o200k_base token | 1780974 | 441973 |
| 单任务 token P95 | 5902 | 927 |
| 累计管道往返 | 475.55 ms | 317.61 ms |
| 单任务往返 P95 | 1.251 ms | 0.837 ms |

此处节约的 75.2% 只适用于从列表找到指定调用的任务。另取三套工具都成功且严格调用全部匹配的 483 个函数，覆盖 795 个调用点，按换行归一化后的完整正文计，精简 DFA 347066 token，IDA 467456，Ghidra 433802。没有跨工具延迟结论。

## 回归与代价

沿用[上次 30 个 PE 和 ELF 输入](./2026-12-19-native-scheduled-call-labels.md)，每个会话模式各回放 269562 条 `explain rva:<入口> 256`。没有新增错误、空正文或首行地址移动。精简正文净增 116389 个 token，平均每条增加 0.43，普通正文净增 637256 个。两种会话分别新增 9 和 22 次续页，逐项核对 `next` 和显式偏移相同。保留已有格式串、字段名和宽文本预览。尝试省略这些文本会让调用来源更难确认。

Windows NTFS 临时目录下运行 56 项 CTest 和 11 项评分工具单测。构造样本另覆盖错误的跳表入口、隐藏结果指针、相同目标的不同调用、共用异常入口、绕过赋值和落在指令内部的异常入口。上述收益集中在部分库，未编码的 C 函数和复杂转发仍是主要缺口。
