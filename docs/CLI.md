# dfa 命令行

## 原生静态查询

| 选项 | 输出 |
| --- | --- |
| `--header` | 格式、文件字节数，以及文件头能确定的架构和入口。PE 给出 RVA，ELF 给出虚拟地址，Mach-O 的 LC_MAIN 给出文件偏移 |
| `--header-first` | 先输出文件头，再输出查询结果 |
| `--explain=RVA` | 自动选择函数正文的表示。直接打开 PE64 时默认解释入口。加 `--from=指令地址` 可查看函数内的局部正文 |
| `--asm=RVA` | 指令及操作数 |
| `--function-asm=RVA` | 函数可静态探索的汇编 |
| `--decompile=RVA` | 内置伪 C，保留未建模指令的汇编 |
| `--xref=RVA` | 引用该地址的来源，带 `call`、`branch`、`address`、`memory` 等类别 |
| `--branch=RVA`、`--origin=RVA,寄存器` | 局部条件分支或寄存器值来源，可搭配 `--from=RVA` 指定起点 |
| `--guards=RVA` | 在所属函数中反向查找到该指令的条件分支，按距离和 RVA 排序。缺少函数元数据时可用 `--from=入口` |
| `--function-asm=A,B,C` | 按输入顺序返回各函数的汇编页。每个地址独立使用行数、分页和覆盖说明 |

地址默认按十六进制解释。可用 `entry`、`va:HEX`、`off:HEX`，xref 还接受 `dec:十进制RVA`。默认最多 12 行，`--native-limit=N` 可取 1 至 4096。函数视图及 xref 可以用 `--native-skip=N` 翻页。JSON 会给出下一页的 `next_skip` 或下一条指令的 `next_rva`。

函数正文按页生成。伪 C 页的 `rva` 指向本页第一行对应的指令。一行可以覆盖多条指令，例如一个条件写入。正文中的 `L1234` 和 `L1234:` 都可直接用作查询地址。自动视图会直接列出仍需按汇编理解的指令，`scope` 中的 `inline assembly` 适用于整个已分析范围。

`explain` 会省去可从寄存器推断的访存宽度。`eax = [rcx]` 读取 32 位，`eax = [mem64[rcx]+16]` 先读 64 位指针，再在偏移 16 处读 32 位。向内存写立即数时仍会标出宽度，例如 `mem8[rcx] = 1`。`push(r15..r12)` 表示依次压入 `r15, r14, r13, r12`。同一出口的连续比较可显示为短路条件，分页行的 `rva` 指向第一条比较指令。用 `--asm` 可按这个地址核对原始操作数和顺序。

每次函数查询最多探索 4096 条可达指令。`next_skip` 用于翻阅当前已分析的正文。触及探索上限时，`explain` 还会返回 `resume_from`，可以把它原样传给同一函数的 `--from`，从该地址继续查看局部代码。若截断时还有其他分支待查，它们的目标地址也可用作起点。局部视图从指定指令开始，保留该地址之前的跳转目标，并用寄存器名表示进入片段时的值。缺少函数元数据时，`--from` 可在所选起点之后的可执行映射范围内定位，`inferred extent` 表示函数边界由引擎推断。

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
explain entry 12 0 0x1040
function-asm 1020 3
xref 2000 4 128
search invalid configuration
search-next
search-in .rdata 配置错误
search-in 100000000..100100000 example
function-asm 1020,1840,2090 4
guards 186a 3
```

内置伪 C 和 xref 的依赖已随源码提供。Windows x64 另保留显式的 `--ghidra=RVA`，选择它时才需要可选的 Rizin/Ghidra 后端。安装工具为 `tools/install_native_backend.py`。

字符串会话也可直接打开普通数据文件。`search` 将命令后第一个分隔符以后的内容作为完整关键词，可包含空格。命中按文件偏移排序，同一位置分别标注实际匹配的编码。`--native-limit` 控制每页条数，默认 12。`limited` 表示已用完本页额度，`search-next` 继续扫描，最后一页可能为空。`--search-ignore-case` 允许 ASCII 大小写折叠。`search-in` 接受 PE 段名或左闭右开的十六进制文件偏移区间，结果仍使用原文件偏移。ZIP 成员查询的偏移相对于成员开头。

无索引时，默认先在查询范围开头查找。只需要第一处命中时，使用 `--native-limit=1` 即可在找到后返回。继续搜索大范围时，内存宽裕的机器最多用 8 个 CPU 线程并行查找，按文件顺序返回结果。范围过大时改用可复用的读取缓冲区。Windows 上的普通本地文件达到物理内存大小时，可并发预读磁盘块。

`guards` 输出在已探索的函数图上能够区分去向的条件分支。`taken` 表示跳转边可以到达目标，`fall-through` 表示顺序执行的边可以到达。两条边都能到达时省略该分支。每行保留原始指令地址，能在同一基本块内确认标志位来源时附上比较指令。图上存在路径只说明结构上可达。间接跳转、指令重叠、无效字节或达到 1,048,576 条指令预算时，覆盖说明会列出限制。会话复用当前函数的基本块和最近目标的结果。

### GPU 选择

`--gpu=auto` 是默认值。`--gpu=off` 始终使用 CPU。`--gpu=on` 可在支持的查询上主动使用显卡，也可用于测量首次初始化成本。运行需要支持 OpenCL 1.2 的 GPU 驱动，编译只使用仓库自带的头文件和内核。

| 查询 | 执行方式 |
| --- | --- |
| 连续字符串搜索 | 会话中的 `search` 和 `search-in` 会在首次大范围查询时读取已有的 `--search-index` 块索引，跳过能排除的区域，再核对原始字节。首次自动查询由 CPU 扫描。后续大范围搜索可在后台初始化驱动，按需上传 16 MiB 分块。单个搜索区域最多使用显卡总内存的八分之一并封顶 2 GiB，区域超过预算时继续分段扫描。显存内容可在换词后复用。单次或多次指定 `--search=TEXT --gpu=on` 也可使用 GPU。多词查询将每个数据窗口上传一次，并按文件位置合并所有词和编码的命中。显式构建磁盘索引走 CPU 路径。 |
| 批量函数汇编 | 只处理请求的入口。GPU 能独立完成的短页直接返回指令位置，较大的批次可并行预解码常见指令长度和控制转移。CPU 处理未覆盖编码并格式化所请求的指令。自动模式比较会话内同类批次的耗时。每批最多 4096 个地址，结果顺序与输入一致。 |
| 超大函数控制流 | 建立基本块的反向邻接表。窄路径由 CPU 追踪，足够宽的遍历层可在 GPU 上并行展开。已上传的图和可复用的查询结果在会话内保留。 |

需要核对设备和实际工作量时，设置环境变量 `DFA_GPU_TRACE=1`。进程退出时会向标准错误写入设备名、各内核调用次数、GPU 直接完成的函数数，以及上传和回传字节数。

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
