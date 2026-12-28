# Decompiler for AI

`dfa` 是给 AI 用的静态反编译器。支持 x86-64 PE、ELF 和单架构 Mach-O。打开有入口的程序，默认只解释入口函数。简单跳转直接读汇编，算术、条件和循环可读内置伪 C。

可下载 Windows x64 或 Linux x86-64 预编译包。解压后在该目录用 PowerShell 的 `.\dfa.exe` 或 Linux 的 `./dfa` 运行。下例的 `dfa` 表示已将该目录加入 PATH。[下载发行包](https://github.com/mxym/Decompiler_for_ai/releases/latest)

Linux 预编译包在 Ubuntu 22.04 验证，依赖 glibc 2.34 或更新版本，以及提供 `GLIBCXX_3.4.30` 的 libstdc++。其他发行版也可从源码构建。

```sh
dfa program.exe
dfa program.exe --xref=0x2040 --native-limit=4 --json
dfa program.exe --session-compact
```

在会话里每行输入一次查询。同一文件的映射、xref 索引和最近函数的解码结果可以复用。

用当前源码构建的 DFA，想知道谁调用了 `0x2040`、传了什么，可以一次取回第一处直接 CALL 的原指令和一行正文。

```text
explain caller:rva:2040 1
```

把目标写成 `caller:rva:2040,2` 取第二处。返回的 `call.rva` 是实际调用位置，正文可能从更早的赋值开始。若已知调用指令在 `0x1820`，用 `explain call:rva:1820 1` 直接读这一处，省去全局引用查询。需要先挑选调用时，可用 `xref call:rva:2040 4` 列出四处，再用 `explain call:@1 1` 取第一处。

只追第 2 处调用前的 RDX，可用 `origin caller:rva:2040,2,rdx`。只查到达这处的条件，用 `guards caller:rva:2040,2`。

用当前源码构建的 `dfa program.exe --explain=entry --source-map` 可取得[每行伪代码对应的指令地址](docs/CLI.md#伪代码对应的指令)。默认输出省略这组地址。

其他会话示例

```text
explain entry 4
asm entry 3
xref 2040 4
xref 2040 4 4
search-in .rdata invalid configuration
xref @1
asm @1
function-asm 1020,1840,2090 4
guards 186a 3
```

首次查大文件引用时，可以输入 `xref 2040 4 &`，收到 `{"pending":"xref"}` 后继续查询其他地址。输入 `wait` 取回引用页，再用 `@1` 或 `next` 浏览。每个会话可同时保留一个后台查询。

| 想了解什么 | 命令 |
| --- | --- |
| 函数做什么，尽量少看文本 | `--explain=RVA` |
| [按状态展开函数](docs/CLI.md#按状态展开函数)，看各入口的调用和返回写入 | `"--explain=入口[*]"`，再用 `"--explain=入口[3]"` 看状态 3 |
| 指令、寄存器或确切的操作数 | `--asm=RVA` 或 `--function-asm=RVA` |
| 顺序看完整汇编，或核对原始字节 | `--linear-asm=起点..终点`、`--bytes=地址`。整个代码段可用 `--linear-asm=.text --native-limit=all` 导出 |
| 函数的条件、循环和返回值 | `--decompile=RVA` |
| 参数指向了哪些字段，读写多少位 | `--fields=RVA`。没有调试信息也能查偏移和嵌套指针，见[结构体访问](docs/CLI.md#结构体访问) |
| 这个函数调用了谁 | `--calls=RVA`。相同的直接目标只列一次，导入跳板显示目标名。尾跳可用 `--function-asm=RVA` 查看 |
| 哪里引用了某个地址或数据槽 | `--xref=RVA` |
| UTF-8、UTF-16LE 字符串、文件偏移和映像地址 | `--search=TEXT --search-index --json` |
| 连续换词，或只搜指定段 | 会话内用 `search TEXT` 或 `search-in .rdata TEXT`，先返回第一批命中。`limited` 为真时用 `search-next` 继续 |
| 哪些分支能走到一个指令地址 | `--guards=RVA`，返回分支方向及可核对的比较指令 |
| Windows 转储中已采集的代码和数据 | `dfa app.dmp --header` 查看首个模块，`--header=modules` 列出基址，`--explain=va:地址` 自动选择所属模块。当前源码支持[另存模块快照和自有程序取样](docs/CLI.md#运行时镜像) |
| 头部里的 PDB 和文件内的路径 | `--header` 只读元数据，`--header=paths` 额外扫描绝对路径字符串 |
| 复用已确认的函数签名、字段和注释 | `--project=notes.dfa --session-compact`。见[项目文件示例](docs/CLI.md#项目文件) |

## 构建

使用 CMake 3.20 或更新版本和支持 C++20 的编译器。解码器和压缩库源码随仓库提供，反编译、xref 和字符串搜索都可离线构建和使用。

Windows 和 Linux 支持用 OpenCL 1.2 GPU 做字符串匹配、批量函数解码和控制流遍历。首次搜索可直接从 CPU 返回靠前的命中，持续扫描时可在后台启动 GPU。已有的块索引可以直接排除无关数据。CPU 同时处理复杂指令并整理结果。没有可用驱动时使用 CPU。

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

给 `bench_native_context.py` 加 `--session` 或 `--session-compact`，可在一个会话中按固定随机顺序逐个查询函数。每次先查 `explain` 首屏，再查 `calls` 首屏，分别统计两次查询及合计的耗时中位数、P95 和 P99。`first_limited` 记录首屏需翻页的函数数，便于区分内容变短和一页容纳更多内容。

后续改进的重点和验收方法见[优化路线](docs/ROADMAP.md)。开发中的问题、解决方法、复现命令和实测结果见[开发测试日志](docs/devlog/README.md)。并行开发时，每个主题单独写一篇。

## 覆盖范围

[50 个 Win64 项目上的 DFA、IDA 与 Ghidra 对比](docs/devlog/2026-12-20-native-module-comparison.md)记录了首次响应、正文 token、调用实参和控制流覆盖率。可用[批量脚本](tools/native_call_benchmark/README.md)复测。

没有项目文件也能直接查询。若程序内有可用的 DWARF，或 PE 同目录有匹配的 PDB，dfa 会尝试恢复函数签名、参数名和字段名。缺少字段名时仍可显示已经核实的对象基址、字节偏移和读写宽度。见[项目文件和类型来源](docs/CLI.md#项目文件)。

xref 从入口、异常表、导出、TLS 回调和 Guard CF 表开始遍历，也能收录 MinGW 异常落地块里的引用。文件内容足以确定的间接目标会进入索引，未解析转移和不完整的元数据会标在 `scope`。JSON 的 `limited` 表示还有下一页。大索引按段压缩。完整索引超过 256 MiB 缓存配额时，会保存全局范围目录，并按查询保存能放入配额的地址区域。

有 PE 运行时边界的大函数可以用 `explain` 或 `decompile` 连续翻页。大型多分支函数以及代码很短但跳转表很长的函数，默认 `explain` 首页会列出主要入口。若第 1 个导航项是跳转表，输入 `explain @1[37]` 即可打开下标 37 对应的分支。用 `next` 可续读正文，用 `handlers 函数` 可查看 C++ 异常入口。

原生查询和字符串搜索源自 auto-refirst，在这个仓库独立构建。项目以 Apache-2.0 发布，内置 Zydis、Zycore-C 和 miniz 保留各自许可证。[CLI 手册](docs/CLI.md) · [第三方组件](THIRD_PARTY_NOTICES.md) · [来源说明](NOTICE)
