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

## 追加复核：不能把存储类型当成取值方式

两个自写 C17 函数分别读 `short delta[3][4]` 的 `[2][1]` 和标量 `short delta`。按 DWARF 布局计算，两次读取的偏移都是 22（矩阵为 `4+2×(2×4+1)`）。GCC 14.2.0 生成了相同的指令：在各自入口 `+0x1000`、`+0x1010` 从 `[rdi+22]` 读 16 位，**零扩展**到 EAX，4 字节后加一，7 字节后返回。按公式，输入 −1 应得到 65536，不是 0。没有执行被分析的程序。

| 版本 | 矩阵的普通首页 | 完整 JSON 含换行 |
| --- | --- | --- |
| 基线 `0b417b6` | `return mem16[meter + 22] + 1` | 150 字节 |
| 初稿 `34b1738` | `return meter->delta[2][1] + 1`，丢了转换 | 151 字节 |
| 两轮防护 `e9acf7f6`、`c6aba84d` | `return u16(meter->delta[2][1]) + 1` | 156 字节 |

以上各版的标量均为 `return meter->delta + 1`，完整 JSON 同为 151 字节且逐字节相同。这是旧路径已有的限制，本次不改旧标量和自动一维数组。

[合成表达式的命名](../../src/core/native_project.cpp) 只对新支持的有符号数组收紧。保留原本恰好包住一次读取的同宽转换，不给写入左值加转换。仅当完整直线函数的唯一 16 位 MOVZX 读与参数、成员路径和偏移相符，且后续只对返回寄存器做非负常量累加、每步不超过 INT32_MAX，才补 `u16(成员)`。字段名只描述存储，不能替代读取时的扩展。其余未证实的读取保留 `memN[...]`，仍可从 `fields` 查成员和宽度。

复现时保存为 `meter-count-i16.c`，按上文方式分别构建基线、`34b1738` 和当前分支，设置 `$cli`。下述中间树标识用于区分实测版本，不是远端标签。重编后先用符号表和反汇编确认地址，不沿用示例地址。

```c
/* Offline, source-known accounting examples. No calls or external data. */
struct MeterGrid {
    unsigned batch;
    short delta[3][4];
};
struct MeterSummary {
    unsigned batch, cycle, count, rate, flags;
    unsigned short channel;
    short delta;
};

_Static_assert(sizeof(short) == 2, "two-byte element");
_Static_assert(sizeof(unsigned) == 4, "four-byte result");
_Static_assert(sizeof(((struct MeterGrid *)0)->delta[0]) == 8, "four columns");
_Static_assert(sizeof(((struct MeterGrid *)0)->delta) == 24, "three rows");
_Static_assert(__builtin_offsetof(struct MeterGrid, delta[2][1]) == 22, "matrix address");
_Static_assert(__builtin_offsetof(struct MeterSummary, delta) == 22, "scalar address");

unsigned grid_count(const struct MeterGrid *meter)
{
    return (unsigned)(unsigned short)meter->delta[2][1] + 1u;
}

unsigned summary_count(const struct MeterSummary *meter)
{
    return (unsigned)(unsigned short)meter->delta + 1u;
}
```

```sh
gcc-14 -std=c17 -O2 -fPIC -shared -gdwarf-5 -fno-lto -nostdlib meter-count-i16.c -o meter-count-i16.so
readelf -Ws --debug-dump=info meter-count-i16.so
objdump -d -Mintel meter-count-i16.so
for addr in 1000 1010; do
  DFA_CACHE=$(mktemp -d) "$cli" meter-count-i16.so --explain="$addr" --json --gpu=off
done
```

初稿对应的工具未通过新增的 [DWARF 断言](../../tests/test_native_debug.py)（矩阵加 7）。第一轮防护树 `e9acf7f6ebfa7a61c694bac489c2860d9fd861a5` 仅重编 `native_project.cpp`，上文四项定向测试 **4/4**，零跳过，2.95 秒。独立复核者用该工具（SHA-256 `a36c23393344b3c8a7b4d3bc144e9e60616a127c9fd3167d13dd8b326c47de28`）复核矩阵和标量两问，每问新进程和临时缓存，未清系统页缓存。

第二轮把保守回退覆盖到所有新支持的有符号整数数组，不增加算术推断。[Project 构造对照](../../tests/test_native_project.py) 第 14 条（`+0x10d0`）在第一轮工具上实测为 `return u64(u64(item->counts[2]) + 7)`。但写入 EAX 已清空 RAX 高半，若 i32 元素为 −1，正确值为 4294967302，不是 6。第二轮是 `return u64(u64(mem32[item + 16]) + 7)`，`fields` 仍为 `item->counts[2] +0x10 read32`，原始汇编不变。另有同宽显式转换、多次读取、越过整数提升上限、写入左值和无符号对照。

第二轮树 `c6aba84d2832fc920d31c8b9273c821dc8cbfc1a` 仍仅重编 `native_project.cpp`。四项定向测试 **4/4**，零跳过，3.01 秒；工具 SHA-256 `042bba5f9b1deb3641c08b0903fc24032a8844390eb4d0441369beda0e8f277b`。这里的秒数不是查询延迟，仍未跑完整 55 项。

独立复核者用第二轮工具重查五个普通首页。矩阵和标量与第一轮逐字节相同（156、151 字节），miniz 一问及配对 PE/PDB 两问与初稿逐字节相同（468、147、146 字节）。各问均正常退出；这些是完整 JSON 的 UTF-8 字节数，含末尾换行。
