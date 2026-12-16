# 2026-12-16 · 准确显示定长数组成员，不挤掉已有字段

普通 `explain` 现在能把固定偏移还原为成员名和下标。miniz 的默认首页多了 8 个字节，但读者不用再对照结构体布局手算行列。

## 原因与改动

- [DWARF](../../src/core/native_debug.cpp) 读取 C 族行主序、固定零起点的两条范围；[PDB](../../src/core/native_pdb.cpp) 要求匹配的 AMD64 C/C++ 模块证据、直接相连的两层 `LF_ARRAY`、整除的行和元素字节数。跨模块缓存不携带语言许可。只为落在声明范围内、对齐、恰好一个整数或布尔元素宽的读取或写入加二维下标。不从地址猜维度，不给局部数组套扁平下标。
- 没有调试信息时，[Project](../../docs/CLI.md) 可手写 `Order+0xa u16 line.data[4]`。旧版拒绝此行，退出 3；现在按整个数组范围检查冲突，`fields` 显示 `order->line.data[2] +0xe read16`。这是一维声明，不是自动识别。六个构造用例有无声明的 `function-asm` 相同；尾后、错位、跨元素、窄读和运行期下标不套用名称。
- **开发中发现的回归**：早期二维实现让矩阵占掉普通成员名额，`u16 data[2][3]` 后接 16 个各有 16 个字段的子结构，旧候选在 `+0x1020` 只返回 `return mem16[order + 522]`。现在返回 `return order->c15.value15`，字段证据为 `+0x20a read16`。这里的旧候选是树 `a43d90fa9bba73d86adee75efeafeac6ce1a5726`，不是原 main。
- 每个已验证的数组只计一个成员。DWARF 保留原 256 个普通、128 个浮点名额；遍历期间另收至多 128 个矩阵候选，展开后优先保留原有成员和最早的矩阵，缓存和返回均不超过 384 项。此处计成员数，不表示容器容量。测试覆盖 255 个普通成员后接函数局部别名、256 个普通成员、再叠加 127 或 128 个浮点成员。每组在同一编译单元内调换入口顺序并重查，验证缓存命中不挤掉别名、不串用字段。另测相同读取在 `2×3`、`3×2` 声明下分别取 `[1][0]`、`[1][1]`，读取两个元素的 `read32` 保持未命名。

## 独立的普通首页对照

先用源声明、实际指令和匹配调试记录确定答案，再各取一次普通首页。被分析产物从未执行。以下地址只对应本次产物，重编后按符号或导出表重新找入口。字节数不是 token 数。

| 输入 | 基线 → 候选 | 静态依据与代价 |
| --- | --- | --- |
| 仓库自带 miniz 3.1.2，GCC 14.2.0 重编 ELF | `mem16[d+0x83ca]=1` → `d->m_huff_count[0][256]=1` | `tdefl_start_dynamic_block` 入口 `+0x1feb`，实际写入 `+0x1ffd` 为 16 位常数 1。`d` 在 RDI，成员从 33226 开始，`(33738-33226)/2=256`，每行 288。整条语句 17 → 25 字节，两版均 `limited=true, next_skip=11`。 |
| 自写 Win64 C 编译对照，匹配的 PE/PDB | `return mem16[order + 16]` → `return order->line.data[1][0]`；另一函数 `return order->value` 不变 | `+0x1000` 与 `+0x1010` 均从 `[rcx+0x10]` 读 16 位。前者偏移 `8+2+6`，两层数组占 12、6 字节，元素 2 字节；后者直接偏移 16。返回文本 24 → 29 字节，标量整份 JSON 相同。 |

实际读写地址和宽度来自独立汇编与调试记录，不表示首页另有一行物理指令。miniz 的写入折在入口文本块。以上初测分别在 DWARF 独立树 `1945cd9d9d92da5d39ca21ec4b77404b11607114`、增加 PDB 的 `a43d90fa` 树上，均与同一基线对照。

## 怎么复现

基线 `0b417b6fd82208e432a479eea2f2c2a342f50949`。Ubuntu 22.04.5 x86-64，GCC/G++ 11.4.0、CMake 3.22.1、Make 4.3、Python 3.10.12。`$before` 和 `$after` 分别指向基线和候选源码的绝对路径，构建目录独立。以下是从头复现命令。只生成一套对照输入供两版共同读取。

```sh
for src in "$before" "$after"; do
  cmake -S "$src" -B "$src/build" -G 'Unix Makefiles' -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=gcc-11 -DCMAKE_CXX_COMPILER=g++-11 -DBUILD_TESTING=ON
  cmake --build "$src/build" --parallel 2
done
ctest --test-dir "$after/build" -R '^native_(project|debug|fields|pdb)$' --no-tests=error --output-on-failure
out=$(mktemp -d)
cd "$before"
gcc-14 -O1 -fno-inline -fPIC -shared -gdwarf-5 -fno-lto third_party/miniz/miniz_tdef.c -o "$out/libtdef-holdout.so"
readelf -Ws "$out/libtdef-holdout.so" | grep ' tdefl_start_dynamic_block$'
objdump -d -Mintel --disassemble=tdefl_start_dynamic_block "$out/libtdef-holdout.so"
cd "$out"
```

Win64 对照在 `$out` 中将以下内容保存为 `matrix.c`，用 Zig 0.15.2（Clang 20.1.2）生成配对文件。实际比对前核验 PE 与 PDB 的 GUID 和 age、过程与形参位置。

```c
typedef unsigned short u16;
struct Line { u16 kind; u16 data[2][3]; };
struct Board { u16 reserved[4]; struct Line line; };
struct ScalarReading { u16 reserved[8]; u16 value; };
_Static_assert(sizeof(u16) == 2, "16-bit cell");
_Static_assert(sizeof(((struct Line *)0)->data) == 12, "six cells");
_Static_assert(sizeof(((struct Line *)0)->data[0]) == 6, "three cells in one row");
_Static_assert(__builtin_offsetof(struct Board, line.data[1][0]) == 16, "matrix displacement");
_Static_assert(__builtin_offsetof(struct ScalarReading, value) == 16, "scalar displacement");
unsigned sample_board(const struct Board *order) { return order->line.data[1][0]; }
unsigned sample_scalar(const struct ScalarReading *order) { return order->value; }
```

```sh
zig cc -target x86_64-windows-gnu -std=c17 -O2 -fomit-frame-pointer -g -gcodeview -nostdlib \
  -fno-stack-protector -fno-lto -fno-sanitize=all -funwind-tables -c matrix.c -o matrix.obj
zig lld-link /dll /noentry /nodefaultlib /export:sample_board /export:sample_scalar \
  /out:matrix.dll /debug:full /pdb:matrix.pdb /opt:noref /opt:noicf /Brepro matrix.obj
objdump -p -d -Mintel matrix.dll
for cli in "$before/build/dfa" "$after/build/dfa"; do
  DFA_CACHE=$(mktemp -d) "$cli" libtdef-holdout.so --explain=1feb --json --gpu=off
  DFA_CACHE=$(mktemp -d) "$cli" matrix.dll --explain=1000 --json --gpu=off
  DFA_CACHE=$(mktemp -d) "$cli" matrix.dll --explain=1010 --json --gpu=off
done
```

## 集成实测和局限

首次九文件树 `0fa91d7ba2a215d05b7ef4f09320d31f8d01964b` 从独立 PDB 构建副本增量重编 `native_debug.cpp` 和 `native_project.cpp`，其余 81 个对象不变。四项定向回归 **3/4**，2.34 秒。失败的是 [native_debug](../../tests/test_native_debug.py) 新测试：字段、偏移和宽度正确，但测试把普通 `--session` 的 `fields` 行当成单发 JSON，漏了十六进制 `at` 键。

仅在三个预期字典补齐各自的 `at` 后，源码与测试树 `426c38e342ccca2b337d43e43c331fd2d3dd6493`（不含本日志）。核对相同 CLI、83 个对象和 55 条注册后，未重编，只续跑 `ctest --test-dir build -R '^native_debug$' --no-tests=error --output-on-failure`，**1/1** 通过，零跳过，1.30 秒。CLI SHA-256：`fc01ee339c25b2236412da35a063a08be14927e973ea8303b80c5b9c4fea93c9`。

独立复核者用同一集成 CLI 回放上述三问，每问新进程、新临时缓存，未清系统页缓存。三份回复与对应的早期候选逐字节相同，均正常退出。完整 JSON（含换行），从基线到集成版分别为 460 → 468、142 → 147、146 → 146 字节。

上面秒数是测试耗时，不是冷启动或查询延迟。未跑完整 55 项、Windows 本机构建、无符号程序覆盖率、内存或 P95 测量；也不把上述两种编译输入外推为普遍命中率。
