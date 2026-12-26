# 原生查询和搜索直接读取输入文件

对照 `54430cd`。移除 ZIP 目录、按编号选择成员、解包、递归分析和成员缓存。普通分析不再探测文件尾的归档目录。带额外尾部数据的 ELF、Mach-O 仍按可执行映像处理。普通数据可以直接按文件偏移读字节、搜字符串。Windows 转储继续按模块选取已采集内存，保留 VA、RVA 和当前转储文件的物理偏移。

删除归档实现、专测归档目录的测试和 miniz 的归档源码。UTF-8 校验和码点输出移至 `dfa/utf8.hpp`，供 PDB、项目文件、路径、二进制数据和转储复用。索引的 CRC-32 实现改名为 `crc32.cpp`，保留 zlib 编解码。对外 C++ 接口有源码变更，`visit_native_session` 和 `visit_native_queries` 的路径之后直接传查询模式，会话回调之后是 GPU 选项。单点 `query_native_file` 签名不变。

## 复测

Windows x64、MSVC 19.50 Release。先保存基线程序，再在同一构建目录编译新版，计时时将两个程序放在同一目录。可从源码根目录运行以下定向检查。

```powershell
cmake -S . -B build -A x64
cmake --build build --config Release --target dfa dfa_search_blocks_unit dfa_search_disk_unit dfa_xref_unit dfa_current_image_unit --parallel 4
ctest --test-dir build -C Release --output-on-failure -R '^(standalone|native_query|evidence_views|search_ranges|native_elf|native_elf_split|native_macho|native_project|native_debug|native_pdb|native_coff|native_go|native_seh|runtime_image|xref_unit|search_blocks_unit|search_disk_unit|current_image_unit|analysis_gpu_off)$'
```

- 19 项通过。混合用例改用直接输入，保留中英文结果、UTF-16LE 跨块命中、同尺寸和时间戳的文件替换、批量查询、线性汇编、符号调用和 xref 覆盖。MinGW GCC 对修改过的编译单元做了语法检查。安装目录的程序可列出转储模块，许可证随安装保留。
- 另用 PE、ELF、Mach-O、无入口库、原始数据和两种转储布局比较 192 次独立命令或会话的退出码、标准输出和标准错误，全部相同。两份另存的模块转储与旧版逐字节一致。旧版 11 个选项分别单用、与汇编、搜索、精简会话合用，44 次均返回普通未知参数错误，退出码 2。没有生成展开目录。
- 取独立组 8 份、新项目组 10 份、MSVC 组 14 份自编译 DLL。按真值文件的 `sites` 升序，从第一个开始以 `max(1, ceil(len(sites)/64))` 为步长抽样。每处查 `explain call:rva:地址 1`、`asm rva:地址 1`、`bytes rva:地址 5`。每份文件的前 8 个不同目标另查调用方 `calls`、目标 `xref` 和 `decompile`、调用点 `guards` 和 ECX、首个栈槽的 `origin`。分别正反顺序重放普通和精简会话，关闭 GPU。共 1,871 个调用点，28,500 条 JSON 全部逐字节相同，无错误。只运行 DFA，没有执行被分析文件。
- 单独链接两个静态库，核对单点、批量、混合会话三种 C++ 入口和按 VA 选转储模块。以 Python zlib 与 miniz 双向压缩解压 13 组 1 字节到 1 MiB 的数据，分段和整段 CRC-32 都相符。新旧版能互读同一路径的 xref 索引，无重写。本机测试盘是 exFAT，不支持 USN，两版都没有持久化搜索块索引，未验证 NTFS 上搜索索引的跨进程复用。

## 体积和耗时

`src`、`include` 合计净减 1,852 行。可执行文件 5,878,272 → 5,742,592 字节，减少 132.5 KiB。`--help` 从 32 行、2,634 字节缩到 28 行、2,393 字节，含 Windows 换行。

Python 从创建新进程前计时到读到首行，普通 PE 使用 `tests/test_native_query.py` 的 `image()`。精简会话关闭 GPU。先预热 4 轮，再交替新旧顺序 40 轮。下表是毫秒，有并行工作，只作筛选。

| 首行 | P50 | P95 |
| --- | ---: | ---: |
| PE 默认视图加 `--json` | 24.42 → 23.87 | 49.03 → 40.98 |
| PE 会话 `explain entry 1` | 27.66 → 25.33 | 46.59 → 42.95 |
| MSVC Expat 会话 `explain call:rva:14de 1` | 28.31 → 28.17 | 60.04 → 56.89 |

用随机种子 26011 生成 16 MiB 普通数据，在 `(11 + 10 * i) * 128 KiB - 3` 处写入 `label-26-{i}-fixture`，i 从 0 到 9，偶数用 ASCII，奇数用 UTF-16LE。12 个词中 10 个命中，CPU 交替 24 轮。单次命令查 `--search-in=1..ff0000` 的中位数 36.93 → 37.51 毫秒。精简会话先查全文件再查区间，24 问连同全部续页 13.40 → 13.35 毫秒。命中、编码和偏移一致。两版都有末页为空的情况，改变提问间隔时，后台过滤进度可改变是否需要最后一次空续页。这里按完整结果比较，不据此断言启动或搜索加速。
