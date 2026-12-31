# Decompiler for AI

伪代码里的 `$` 表示十六进制位移，例如 `[rsp+$20]` 表示栈指针加 32 字节。地址、RVA、位掩码和魔数沿用 `0x`。原始 `--asm` 和命令行地址输入不变。

v0.8.0 的 `--explain=entry --detail=full` 会把可验证的分支和循环整理成条件块、`break`、`continue` 和局部 `switch`。共享出口等位置仍可能保留 `goto`。合并后的表达式可用 `--source-map=full --json` 逐行核对来源。标有 `[possible]` 的调用目标仍需满足行内条件。

`--explain` 的 `v0` 等短名表示有指令依据的局部值。切片默认用表达式和逐行的分支简记，`--detail=full` 可展开。批量读取可用 `dfa FILE --session=refs`，每页用 [expand_session.py](tools/expand_session.py) 还原普通 JSON v2。参见[命令行约定](docs/CLI.md)。

首次查看函数可用 `dfa FILE --explain=context:entry --budget=tokens:240 --json`，同时取得摘要、局部字段证据、调用和数据引用。预算按行估计，实际 Token 可能更多。用返回的 `next` 续读。详见[一次了解函数](docs/CLI.md#一次了解函数)。

在 Windows x64 PE 或 Linux x86-64 ELF 上，用 `--explain=slice:back:entry,return` 追踪整数返回值的来源，用 `--explain=slice:forward:entry,arg1` 看首个整数参数的影响。用 `--explain=layout:entry` 按对象来源核对跨函数字段访问。加 `--source-map=full --json` 可逐行追到机器指令，覆盖缺口见 `coverage.unresolved`。参见[切片](docs/CLI.md#按需追踪一个值)和[字段证据](docs/CLI.md#跨函数字段证据)。`--header --detail=full` 展开局部熵、API-set 和可用的 Go 类型信息。

`dfa` 是给 AI 用的静态反编译器。v0.8.0 正式支持 Windows x64（PE）和 Linux x86-64（ELF）。已有的单架构 Mach-O 读取能力不在本次发行支持范围内。打开有入口的程序，默认只解释入口函数。简单跳转直接读汇编，算术、条件和循环可读内置伪 C。

从 v0.3.0 升级时，请从脚本中移除 `--gpu` 及其取值。自 v0.5.0 起，搜索仅用 CPU，无需 OpenCL。

可下载 Windows x64 或 Linux x86-64 预编译包。解压后在该目录用 PowerShell 的 `.\dfa.exe` 或 Linux 的 `./dfa` 运行。下例的 `dfa` 表示已将该目录加入 PATH。[下载发行包](https://github.com/mxym/Decompiler_for_ai/releases/latest)

Linux 包在 Ubuntu 22.04（glibc 2.35）验证，已静态链接 libstdc++。

```sh
dfa program.exe
dfa program.exe --header --json
dfa program.exe --list=functions --sort=size --native-limit=4 --json
dfa program.exe --list=summary:entry --json
dfa program.exe --explain=entry --source-map=delta --json
dfa program.exe --session
```

`--session` 每行输入一次查询，默认返回紧凑 JSON v2。`--session=full` 保留独立指令行。会话复用文件映射、xref 索引和最近函数的解码结果。JSON v2 返回的 `at` 可直接用于下次查询。地址写成 `0x2040` 或 `rva:2040`，行数仍用十进制。续页只需输入 `next`。用 `dfa --help=commands` 查看命令行和会话语法。

从旧版迁移时请注意，`--json` 默认为 v2，解析数值地址的脚本需显式选 `--json=v1`。每条输入只返回一条结果，出错时检查 `error`。详见[协议和错误处理](docs/CLI.md#自动化查询与-json-v2)。

想知道谁调用了 `0x2040`、传了什么，可以一次取回第一处直接 CALL 的原指令和一行正文。

```text
explain caller:rva:2040 1
```

把目标写成 `caller:rva:2040,2` 取第二处。`call.at` 是实际调用位置，正文可能从更早的赋值开始。若已知调用指令在 `0x1820`，用 `explain call:rva:1820 1` 直接读这一处，省去全局引用查询。

只追第 2 处调用前的 RDX，可用 `origin caller:rva:2040,2,rdx`。只查到达这处的条件，用 `guards caller:rva:2040,2`。

`--source-map` 返回[每行伪代码对应的指令地址](docs/CLI.md#伪代码对应的指令)，`--source-map=delta` 对同一组地址做差分编码。默认省略映射。

在新会话里，若 `calls` 返回的 `first_handle` 为 `@call:1`，可在其他查询后用这个编号回到第一个调用点。

```text
calls direct:entry 4
asm entry 3
explain @call:1 4 source-map=delta
```

首次查大文件引用时，可输入 `xref 0x2040 4 &`，后台建索引期间继续查正文。用 `status` 看进度，`wait` 取回引用页，或用 `cancel` 取消。关闭输入会取消未领取的任务。Windows 在 NTFS 和 exFAT 上复用持久化索引前都会[校验相关文件内容](docs/CLI.md#缓存与退出码)。

| 想了解什么 | 命令 |
| --- | --- |
| 不知道地址，先找函数、导出、符号或跳表 | `--functions`、`--exports`、`--symbols`、`--switches`。前三项可用 `=名称片段` 过滤，最后一项可用 `=RVA` 限定函数 |
| 函数做什么，尽量少看文本 | `--explain=RVA` |
| [按状态展开函数](docs/CLI.md#按状态展开函数)，看各入口的调用和返回写入 | `"--explain=入口[*]"`，再用 `"--explain=入口[3]"` 看状态 3 |
| 指令、寄存器或确切的操作数 | `--asm=RVA` 或 `--asm=func:RVA` |
| 顺序看完整汇编，或核对原始字节 | `--asm=起点..终点`、`--bytes=地址`。整个代码段可用 `--asm=section:.text --native-limit=all` 导出 |
| 函数的条件、循环和返回值 | `--explain=RVA --detail=full` |
| 参数指向了哪些字段，读写多少位 | `--fields=RVA`。没有调试信息也能查偏移和嵌套指针，见[结构体访问](docs/CLI.md#结构体访问) |
| 这个函数调用了谁 | `--calls=RVA`。相同的直接目标只列一次，导入跳板显示目标名。已核实的直接尾跳单列为 `tail`，跳转目标或栈状态无法确认时查看 `coverage.unresolved` |
| 哪里引用了某个地址或数据槽 | `--xref=RVA` |
| UTF-8、UTF-16LE、UTF-16BE 字符串及地址 | `--search TEXT --json`。用 `--search-ignore-case` 忽略大小写，非 ASCII 关键词采用 Unicode 单码点折叠 |
| 哪些区间受异常处理程序保护 | `--handlers=RVA --json`，按页查看保护区间、清理动作与落地块 |
| 连续换词，或只搜指定段 | `--search TEXT --region=.rdata`，会话内用 `search region=.rdata TEXT`。`limited` 为真时用 `next` 继续 |
| 哪些分支能走到一个指令地址 | `--guards=RVA`，返回分支方向及可核对的比较指令 |
| Windows 转储中已采集的代码和数据 | `dfa app.dmp --header` 查看首个模块，`--header=modules` 列出基址，`--explain=va:地址` 自动选择所属模块。当前源码支持[另存模块快照和自有程序取样](docs/CLI.md#运行时镜像) |
| 头部里的 PDB 和文件内的路径 | `--header` 只读元数据，`--header=paths` 额外扫描绝对路径字符串 |
| 复用已确认的函数签名、字段和注释 | `--project=notes.dfa --session`。见[项目文件示例](docs/CLI.md#项目文件) |

## 构建

使用 CMake 3.20 或更新版本和支持 C++20 的编译器。解码器和压缩库源码随仓库提供，反编译、xref 和字符串搜索都可离线构建和使用。

本版 Release 使用 MSVC 19.50 或 GCC 15.2。搜索和反编译均在 CPU 上运行。

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release --parallel
ctest --test-dir build -C Release --output-on-failure
```

Windows 的可执行文件名为 `dfa.exe`，Linux 为 `dfa`。常规回归可选用 Python 3.10 或更新版本运行。将此项目用于其他 CMake 工程时，可链接 `dfa::core` 并包含 `dfa/native_query.hpp`。

大文件测试使用临时生成的 PE 样本。把命令末尾的路径换成本机构建的可执行文件。

```sh
python tests/test_native_xref_large_code.py build/dfa
python tests/test_native_xref_runs.py build/dfa
python tests/test_native_xref_oversize.py build/dfa
```

要测自己的 PE，可运行 `python tools/bench_native_xref.py build/dfa program.exe --rounds 5`，分别查看首次建索引和新进程复用索引的时间。`python tools/bench_native_context.py build/dfa program.exe` 使用 `o200k_base` 统计 `explain` 默认 12 行首屏以及已探索正文所有页的 JSON token，包含地址和覆盖说明。

给 `bench_native_context.py` 加 `--session` 或 `--session=full`，可在一个会话中按固定随机顺序逐个查询函数。每次先查 `explain` 首屏，再查 `calls` 首屏，分别统计两次查询及合计的耗时中位数、P95 和 P99。`first_limited` 记录首屏需翻页的函数数，便于区分内容变短和一页容纳更多内容。

后续改进的重点和验收方法见[优化路线](docs/ROADMAP.md)。开发中的问题、解决方法、复现命令和实测结果见[开发测试日志](docs/devlog/README.md)。并行开发时，每个主题单独写一篇。

## 覆盖范围

0.4.0 在 Win64 和 Linux x86-64 上增加了生命周期入口、文件布局提示和函数摘要。首次查看程序可用 `--list=strings,min-length=8 --sort=refs` 找直接引用较多的字符串，用 `--list=imports` 确认外部依赖。伪代码默认显示短符号名和十六进制偏移。核对实际指令可用 `--asm=func:entry`。

0.3.0 改进了 Win64 栈参数和 SysV AMD64 调用恢复，能跟踪更多跨块赋值和浮点参数。ELF64 可从 `.eh_frame` 和 LSDA 读取异常路径。Win64 增加 Rust MSVC `panic=unwind` 的 FH3 和静态链接 CRT（`/MT`）的 FH4、SEH 识别。间接调用和无调试信息的对象类型仍可能无法确定。

[50 个 Win64 项目上的 DFA、IDA 与 Ghidra 对比](docs/devlog/2026-12-20-native-module-comparison.md)记录了首次响应、正文 token、调用实参和控制流覆盖率。可用[批量脚本](tools/native_call_benchmark/README.md)复测。

没有项目文件也能直接查询。若程序内有可用的 DWARF，或 PE 同目录有匹配的 PDB，dfa 会尝试恢复函数签名、参数名和字段名。缺少字段名时仍可显示已经核实的对象基址、字节偏移和读写宽度。见[项目文件和类型来源](docs/CLI.md#项目文件)。

xref 从入口、异常表、导出、TLS 回调和 Guard CF 表开始遍历，也能收录 MinGW 异常落地块里的引用。文件内容足以确定的间接目标会进入索引，未解析转移和不完整的元数据会标在 `scope`。JSON v2 用 `next` 指示续页。大索引按段压缩。完整索引超过 256 MiB 缓存配额时，会保存全局范围目录，并按查询保存能放入配额的地址区域。

有 PE 运行时边界的大函数可以用 `explain` 或 `explain detail=full` 连续翻页。大型多分支函数以及代码很短但跳转表很长的函数，默认 `explain` 首页会列出主要入口。若第 1 个导航项是跳转表，输入 `explain @1[37]` 即可打开下标 37 对应的分支。用 `next` 可续读正文，用 `handlers 函数` 可查看 C++ 异常入口。

原生查询和字符串搜索源自 auto-refirst，在这个仓库独立构建。项目以 Apache-2.0 发布，内置 Zydis、Zycore-C 和 miniz 保留各自许可证。[CLI 手册](docs/CLI.md) · [第三方组件](THIRD_PARTY_NOTICES.md) · [来源说明](NOTICE)
