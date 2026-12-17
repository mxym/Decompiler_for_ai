# 实参证据：保留栈读取、拒绝错位公式、区分浮点中间值

基线为 [0b417b6](https://github.com/mxym/Decompiler_for_ai/commit/0b417b6fd82208e432a479eea2f2c2a342f50949)。下面三份自写数值程序暴露了不同问题：Win64 例少显示一次读取，ELF 整数例把错误的参数代入了公式，浮点例则让形参和中间值重名。只静态分析编译产物，不加载或执行它们。

**验证边界**：三项整合后，定向回归 `native_debug`、`native_stack_inputs` 均通过，未运行全套测试。下文的真实编译产物对照来自各自的单项候选，不是整合版本的重复实测。

## Win64：未使用读出的值，不等于没有读

`blend5` 先在 +1000 把第五个整型参数从 `[rsp+0x28]` 读入 EAX。+1009 的 LEA 在用到这个值前完整覆盖了 EAX。+100d 的 ADD 又读了相同地址。原叶函数表达式只累计栈读取次数，代入参数名后只剩第二次读取。修正后普通 `explain` 是：

```text
v1 = mem32[entry_rsp + 40]
return u32((c ^ d) + (a ^ b) + tail)
```

第一行是新增的独立读取；返回式没变，不假设两次读到相同的值。普通回复仍是一个锚在 +1000 的 JSON 项，内含两行，不是两个独立的首页项。六条 `function-asm` 原始指令逐字节不变。

这条规则只在入口可核对、已声明、无帧无分支的短 Win64 整型叶函数中启用，要求同一栈槽恰有两次 32 位读，第一次在入口写 EAX 且值未经使用就被完整覆盖。复用逐次读取标记并保留原来的窄化规则。加载器入口、混合签名、地址别名、额外内存操作、局部帧、缺少入口证据及声明名与 `entry_rsp` 冲突等均不适用。不能据此判断源码是否包含 `volatile`。

## ELF：确定错位时不把默认顺序当作事实

两个同签名的函数都应该计算 `base * 3 + fee`。这份 GCC 产物没有显式 `DW_AT_calling_convention`，但每个参数都有覆盖本函数的直接 `DW_OP_regN` 位置。

| 函数 | base | fee | reserve | budget | 旧版普通结果 |
| --- | --- | --- | --- | --- | --- |
| estimate | RDI | RSI | RDX | RCX | `return u32(base * 3 + fee)` |
| settle | RCX | RDX | R8 | R9 | `return u32(budget * 3 + reserve)` |

`settle` 实际使用 RCX 和 EDX，却按默认 SysV 第四、第三个参数命名。代入 (2, 3, 5, 7)，正确结果是 9 而不是 26，这是代数核对。去掉名字改写成 `arg4`、`arg3` 依然会误导。

只在满足条件的普通整型函数上，记录当前函数的直接单寄存器位置与默认顺序是否冲突。缺失、分片或复合位置本身不构成冲突。即使没有其他可命名的局部变量也保留这个标记。普通 `explain` 和 `decompile` 遇到已证实的矛盾，改用现有原始指令页，说明 `assembly; DWARF input locations conflict with SysV`。例如 `settle`：

```text
+1010  lea eax, [rcx+rcx*2]
+1013  add eax, edx
+1015  ret
```

这里保留 EAX 的物理运算，不再单独声称返回类型，也不猜另一套 ABI 或改写调用方、字段查询、用户 Project 声明。正常的 `estimate` 仍给出完全相同的具名公式。

## 浮点表达式：形参和中间结果不再同名

用 GCC 14.2.0 编译下文的 `total.c` 后，原版 `explain` 同时给出 `DWARF f64 total(f64 v1@xmm0, f64* p)` 和左侧两行。参数和加法的中间结果都叫 `v1`。这不是算术错误，但很容易把新值当成入口值。

| 旧版 | 独立候选 |
| --- | --- |
| `v1 = xmm0.f64 + f64[arg1]` | `v2 = xmm0.f64 + f64[arg1]` |
| `return v1 - f64[arg1 + 8]` | `return v2 - f64[arg1 + 8]` |

DWARF 确认入口 `v1` 在 XMM0，指针 `p` 在 RDI（第一个整数寄存器，故仍显示为 `arg1`）。编译器产物的 +1000 ADDSD 读取 `p[0]` 并写回求和结果，+1004 SUBSD 读取 `p[1]` 作减数，+1009 RET。普通查询只返回锚在 +1000 的一组两行，不是三条汇编行。对同一份产物用新旧 CLI 各查询一次，只有正文中两处临时名发生变化，作用域逐字相同。

浮点路径在分配有序读取的临时名时没有传入已核实的声明。修正限于返回时的命名步骤：混合形参复用投影前保留的名字，纯整数寄存器形参复用原连续列表。不改变计算、舍入顺序、声明接受条件或原始汇编。

## 实测：三个独立构建

以下是**分别在同一基线上应用单项修改**的结果。每项复用同一份输入文件，各版本分别使用 CPU 会话。普通正文按 `lines[].text` 的 UTF-8 字节数之和计，包括字符串内换行，不另加行分隔符。JSON 按完整回复计，包括末尾 LF。

| 静态查询 | 正文字节，旧 → 新 | JSON 字节，旧 → 新 |
| --- | ---: | ---: |
| Win64 blend5，explain | 36 → 63 | 174 → 202 |
| Win64 blend5，function-asm | 84 → 84 | 269 → 269 |
| ELF estimate，explain | 26 → 26 | 172 → 172 |
| ELF settle，explain | 32 → 35 | 176 → 193 |
| ELF total，explain | 51 → 51 | 211 → 211 |

前两处修正让部分回复变长，换来一次原本漏掉的读取和对错误具名公式的纠正。浮点例只换临时名，没有增加输出字节。没有测算 token、冷启动、热查询、P95 或内存。

## 构建和回归

Ubuntu 22.04.5 x86-64，GCC/G++ 11.4.0、CMake 3.22.1、GNU Make 4.3、Python 3.10.12。各单项均与基线同为 55 项注册，实际只跑下列定向测试。测试耗时不是查询延迟。

```sh
# 基线与各候选分别采用独立源码和构建目录。
cmake -S . -B build -G 'Unix Makefiles' -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON \
    -DCMAKE_C_COMPILER=/usr/bin/gcc-11 -DCMAKE_CXX_COMPILER=/usr/bin/g++-11 \
    -DCMAKE_MAKE_PROGRAM=/usr/bin/make -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
cmake --build build --parallel 2

# 在各自候选的源码目录，以新测试检查旧 CLI（BASE_DFA 为绝对路径，预期失败），
# 再针对候选 CLI 跑注册测试。
# Win64 栈读取单项
python3.10 -B -X utf8 tests/test_native_stack_inputs.py "$BASE_DFA"
ctest --test-dir build -R '^native_stack_inputs$' --no-tests=error --output-on-failure

# ELF 位置冲突单项
python3.10 -B -X utf8 tests/test_native_debug.py "$BASE_DFA"
ctest --test-dir build -R '^native_(debug|project|fields)$' --no-tests=error --output-on-failure

# 浮点临时名单项
python3.10 -B -X utf8 tests/test_native_debug.py "$BASE_DFA"
ctest --test-dir build -R '^native_debug$' --no-tests=error --output-on-failure --output-junit "$PWD/build/targeted.xml"
```

- Win64 单项树 `44d9247be82758c07afcc7b181e895a8d04ad79c`。构造例旧版在 `native_leaf_slots.py:73` 缺首读；新版 1/1 通过，0 跳过，1.11 秒。覆盖同宽有符号存储转无符号返回、栈上第六个实参、名字冲突、SysV 和证据不足的反例。构造例中分开取一行再用 `asm @1` 回看，分别指向 +1010 和 +101d。初次测试外层脚本在注册检查后遇到引号错误，核对 CLI 和测试文件哈希后续跑通过。
- ELF 单项树 `d25e724022f742768454b7097dbac961a4e6c32d`。构造例旧版在 `test_native_debug.py:1298` 给出 `return u32(credit * 3 + prior)`；新版三项 3/3 通过，0 跳过，2.08 秒。覆盖无局部变量、邻居函数、反复查询与分页、缺失和分片位置、仅第二个位置矛盾，以及字段、调用方和显式声明的隔离。
- 浮点单项树 `4868346b0808888c0b715fc82c9b38120e36e750`，只重编 `native_leaf.cpp`。旧版先通过无冲突对照，再在 `test_native_debug.py:1526` 重名例失败。新版 1/1 通过，0 跳过，1.17 秒。混合形参不占名、占 `v1`、占 `v1/v2` 时依次分配 `v1`、`v2`、`v3`，核对普通输出、带分号输出、第二行分页锚和原始汇编；纯整数寄存器形参占 `v1/v3` 时分配 `v2`。

### Win64 栈读取和 ELF 位置冲突两项的组合回归

仅前两项合在同一基线上，源码和测试树为 `a312f0cc7e6d010699a145b25d4718ea8d41e8c5`，不包含浮点临时名修正、固定数组修正或本文。以 ELF 单项构建为起点，在独立目录里针对更新的 `native_debug.hpp` 重编 `native_leaf.cpp`；其余 82 个对象文件相同，55 项注册保持一致。

```sh
ctest --test-dir build -R '^native_(debug|stack_inputs)$' --no-tests=error --output-on-failure --output-junit "$PWD/build/targeted.xml"
```

`native_debug` 1.23 秒，`native_stack_inputs` 1.10 秒，合计 2/2 通过、0 跳过，CTest 总用时 2.34 秒。组合构建没有重跑下列编译实件，也没有重复计入各单项的基线失败次数。

### 三项整合后的定向回归

三项共涉及四个产品文件和两个测试文件。按不同顺序应用，六个文件内容一致；按相反顺序可逐项还原。整合后的源码和测试树为 `19f8d61862a2f1c269a920ed4d968e9773af0cc3`，不含本文及其他分支。相对前两项组合，仅 `native_leaf.cpp` 和 `test_native_debug.py` 有变化。此前单项测试中的 `:1298`、`:1526` 两个断言现位于 `test_native_debug.py:1306` 和 `:1592`，不是新增的失败记录。

在单独的构建目录复用前两项组合的构建结果，83 个对象文件中只有 `native_leaf.cpp.o` 重新编译，另 82 个逐字节相同。复核注册列表仍为 55 项，执行下列两项：

```sh
ctest --test-dir build --show-only=json-v1
ctest --test-dir build -R '^(native_debug|native_stack_inputs)$' --no-tests=error --output-on-failure --output-junit "$PWD/build/targeted.xml"
```

`native_debug` 1.16616 秒，`native_stack_inputs` 0.975612 秒，2/2 通过、0 跳过；CTest 总用时 2.14 秒。这是定向回归，不是查询性能对照。未在此组合中重放下列编译产物。此整合版 CLI 的 SHA-256 为 `2cd897f48124b3550392486db1fdaca2a162ffe2b43778da2ddc4aab0f5f6875`。

## 独立编译对照

以下 `DFA` 分别指向旧版和相应的单项候选。先核对各函数的实际 RVA、操作数和调试位置，再使用示例中的地址。重编时路径、时间戳等可能改变文件哈希，两版 CLI 应复用同一份文件。

### Win64

用自写 C 源生成 Win64 GNU PE，保留 DWARF 5，不加 Project 声明。使用 Zig 0.15.2（Clang 20.1.2）。只做静态查询，不运行生成的 DLL。保存为 `blend5.c`：

```c
typedef unsigned int u32;
_Static_assert(sizeof(u32) == 4, "u32");
__attribute__((ms_abi,noinline))
u32 blend5(u32 a,u32 b,u32 c,u32 d,volatile u32 tail) {
    (void)tail;
    return (a ^ b) + (c ^ d) + tail;
}
```

```sh
zig cc -target x86_64-windows-gnu -std=c11 -O2 -fomit-frame-pointer -g -gdwarf-5 \
    -nostdlib -fno-stack-protector -fno-sanitize=all -funwind-tables -c blend5.c -o blend5.obj
zig lld-link /dll /noentry /export:blend5 /out:blend5.dll /debug:dwarf /opt:noref blend5.obj
# 此构建唯一导出在 +0x1000；重建后先核对导出地址及两次实际读宽。
printf '%s\n' 'explain rva:1000' 'function-asm rva:1000 16' | "$DFA" blend5.dll --session --gpu=off
```

测试使用的 PE SHA-256 为 `896066433c5d025503a3f1f09cbc8f4d97bc767a93285bfd0ae90fa733e33f61`。旧版使用保存的同两问输出，候选另起一次会话。

### ELF：参数位置冲突

用 GCC 14.2.0、GNU binutils 2.44 在 x86-64 GNU/Linux 上编译下面的 `accounts.c`。这是自写的数值对照，不是用户样本。生成的 ELF 只做静态分析，不加载或执行。

```c
typedef unsigned int u32;
_Static_assert(sizeof(u32) == 4, "32-bit accounting");
__attribute__((sysv_abi,noinline))
u32 estimate(u32 base, u32 fee, u32 reserve, u32 budget) {
    (void)reserve; (void)budget;
    return base * 3u + fee;
}
__attribute__((ms_abi,noinline))
u32 settle(u32 base, u32 fee, u32 reserve, u32 budget) {
    (void)reserve; (void)budget;
    return base * 3u + fee;
}
```

```sh
gcc-14 -std=c11 -O2 -fPIC -fomit-frame-pointer -fno-lto -g -gdwarf-5 -nostdlib -shared accounts.c -o accounts.so
readelf -Ws accounts.so
readelf --debug-dump=info accounts.so
objdump -d -j .text -Mintel accounts.so
# 先核对实际导出入口和参数位置；以下为此次构建。
printf '%s\n' 'explain rva:1000' 'explain rva:1010' | "$DFA" accounts.so --session --gpu=off
```

本次 ELF SHA-256 为 `440496659ec54087d95aec83728660793ac8aee134239f38923a16a9942fc934`。比较两版应复用同一份文件；重建时路径等调试信息会影响哈希。

### ELF：浮点临时名

将以下代码保存为 `total.c`。本次编译产物 SHA-256 为 `02353f32f4986e207b0dccc5059976c1ea8498b45d86f8f468556e0c898fb41c`。

```c
double total(double v1, const double *p) {
    double fee = p[0];
    return (v1 + fee) - p[1];
}
```

```sh
gcc-14 -std=c11 -O2 -fPIC -fno-lto -g -gdwarf-5 -nostdlib -shared total.c -o total.so
readelf -Ws total.so
readelf --debug-dump=info --debug-dump=loc total.so
objdump -d -j .text -Mintel total.so
# 导出位置以本次编译为准。
printf '%s\n' 'explain rva:1000' | "$DFA" total.so --session --gpu=off
```

### 不计入改进的反例：省略首个源参数

另用 GCC 14.2.0 默认 ABI 编译 `billing.c`，检查优化器自然省略未用的 `region`。这是**基线独有**的对照。

```c
_Static_assert(sizeof(unsigned int) == 4, "unsigned 32-bit billing");
static __attribute__((noinline))
unsigned int invoice_due(unsigned int region, unsigned int gross, unsigned int credits) {
    (void)region;
    return gross - credits;
}
unsigned int amount_to_post(unsigned int region, unsigned int purchases, unsigned int refunds) {
    return invoice_due(region, purchases, refunds);
}
```

```sh
gcc-14 -std=c11 -O3 -fPIC -fno-lto -g -gdwarf-5 -nostdlib -shared billing.c -o billing.so
readelf -Ws billing.so
readelf --debug-dump=info billing.so
readelf --debug-dump=loc billing.so
objdump -d -Mintel -j .text billing.so
printf '%s\n' 'explain rva:1000' | "$BASE_DFA" billing.so --session --gpu=off
```

局部函数 `invoice_due.isra.0` 的实际位置是 `gross=RDI`、`credits=RSI`，而 `region` 仅有 `DW_OP_GNU_parameter_ref`，不是实际输入寄存器。基线保留 `mov eax, edi; sub eax, esi; ret`，没有错用 `region`，也没有恢复完整名称。未将其算成新修复。

## 缓存适用范围（只读代码复核）

当前函数的调试查询会先清空局部信息。会话按入口、边界和是否为片段匹配已解码函数；需要另建视图时，复用解码和控制流信息，重新核对类型。原始汇编请求在自动命名前返回，字段查询不套用冲突回退。这里没有额外运行测试，不能据此断言超过 4096 条指令的分窗流程、片段查询或调用方摘要也具备相同保护。

## 范围和回退

未在 Windows 主机或 MSVC 上验证。不能据此推断其他 ABI、任意混合参数、间接调用或任意死读取都已恢复。三项可以按各自的修改块分别撤回：

- Win64 栈读取：`native_leaf.cpp` 的整型栈读取路径和 `native_leaf_slots.py`。
- ELF 位置冲突：`native_debug.cpp/.hpp`、`native_function.cpp` 的冲突检测和回退，以及 `test_native_debug.py` 的位置冲突测试。公共头变动需重编依赖项。
- 浮点临时名：`native_leaf.cpp` 的 `float_leaf` 返回前命名和 `test_native_debug.py` 对应的浮点用例。与前两项共享文件，不应回滚整个文件。
