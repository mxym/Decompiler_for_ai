# dfa 命令行

## 原生静态查询

| 选项 | 输出 |
| --- | --- |
| `--header` | 格式、文件字节数，以及文件头能确定的架构和入口。PE 给出 RVA，ELF 给出虚拟地址，Mach-O 的 LC_MAIN 给出文件偏移 |
| `--header-first` | 先输出文件头，再输出查询结果 |
| `--explain=RVA` | 自动选取汇编或内置伪 C，也是直接打开 PE64 时的默认入口视图 |
| `--asm=RVA` | 指令及操作数 |
| `--function-asm=RVA` | 函数可静态探索的汇编 |
| `--decompile=RVA` | 内置伪 C，保留未建模指令的汇编 |
| `--xref=RVA` | 引用该地址的来源，带 `call`、`branch`、`address`、`memory` 等类别 |
| `--branch=RVA`、`--origin=RVA,寄存器` | 局部条件分支或寄存器值来源，可搭配 `--from=RVA` 指定起点 |

地址默认按十六进制解释。可用 `entry`、`va:HEX`、`off:HEX`，xref 还接受 `dec:十进制RVA`。默认最多 12 行，`--native-limit=N` 可取 1 至 4096。函数视图及 xref 可以用 `--native-skip=N` 翻页。JSON 会给出下一页的 `next_skip` 或下一条指令的 `next_rva`。

```sh
dfa sample.exe --asm=entry --native-limit=4
dfa sample.exe --decompile=1020 --json
dfa sample.exe --xref=dec:4128 --native-skip=128 --native-limit=8 --json
```

xref 只沿受支持的静态入口遍历。缺少异常表、遇到解码中断、元数据不全或间接目标未解析时，`coverage` 为 `partial`。寄存器目标的局部分析最多回看七条连续指令。每 4,194,304 条引用单独排序和压缩，跨段查询仍按来源 RVA 和类别排序。指令起点位图的常驻页预算为 128 MiB，压缩引用段的常驻预算另为 128 MiB。输入映射、收集中的引用和排序缓冲会额外占用内存。

## 连续查询

`--session` 每行读取 `模式 地址 [行数 [跳过行数 [起始位置]]]`，每行返回一个 JSON。`--session-compact` 可用 `"scope_ref":"prev"` 复用当前进程上一条成功查询的覆盖说明。单一模式的批量查询可写 `--xref=-` 或 `--asm=-`，每行只给地址。

```text
explain entry 4
function-asm 1020 3
xref 2000 4 128
```

内置伪 C 和 xref 的依赖已随源码提供。Windows x64 另保留显式的 `--ghidra=RVA`，选择它时才需要可选的 Rizin/Ghidra 后端。安装工具为 `tools/install_native_backend.py`。

## 字符串与容器

```sh
dfa directory --search=配置错误 --search=error --search-limit=5 --json
dfa archive.zip --zip-list --zip-skip=0 --zip-limit=32 --json
dfa archive.zip --zip-member=2 --search=hello --search-index --json
dfa archive.zip --zip-member=2 --explain=entry --json
dfa archive.zip --extract --recursive --artifact-root=case-output --json
```

搜索读取 UTF-8 与 UTF-16LE 字符串，返回文件偏移。`--search-index` 构建可复用的块过滤器。`--search-ignore-case` 处理 ASCII 大小写。在支持的机器上自动启用 AVX2。普通 ZIP 支持存储和 Deflate，成员编号从 0 开始。单成员按需展开的默认上限为 512 MiB，可用 `--zip-member-bytes=N` 调整。

批量解包默认写入 `<输入>.dfa/members`，验证路径、CRC 和长度。指定 `--recursive` 后，嵌套 ZIP 在独立目录展开，x86-64 PE 子文件给出入口的短视图。默认递归深度为 4，全树共用 4096 个文件和 512 MiB 的展开预算，分别可用 `--artifact-depth`、`--artifact-nodes`、`--artifact-bytes` 调整。JSON 的 `partial`、`omitted` 和 `first_issue` 记录省略情况。

## 缓存与退出码

用 `DFA_CACHE` 可指定独立缓存目录。Windows 默认在 `%LOCALAPPDATA%/dfa/cache`，其他系统默认使用临时目录下以 `dfa-` 开头的专用子目录。xref/查询缓存总配额为 256 MiB，ZIP 成员有独立配额。

完整 xref 超过配额时，会话仍可查询全部引用。磁盘保留一份全局范围目录，并按查询保存目标 RVA 所在的 64 KiB 区域。新进程可直接查询已保存区域内的任意地址和分页，也能直接判定整片空区域。对于尚未缓存的区域，目录可记录相关指令所在的源地址范围。局部扫描得到的地址、来源和引用类型与首次遍历的摘要一致时，查询直接复用结果。缺少范围或校验失败时，工具重新遍历可达代码，并优先只收集当前区域的引用。

连续查询多个区域时，后台会分批写入缓存。如果等待写入的区域数超过缓存能容纳的文件数，会优先保存最近查询的区域。每个区域写完后即可供其他进程读取，会话正常退出时会等候剩余写入结束。

退出码 0 表示成功，1 表示字符串搜索无命中，2 表示参数错误，3 表示输入或分析错误，4 表示标准输出写入失败。`--json-errors` 将错误信息写入标准错误。`--` 后的参数按文件路径处理。
