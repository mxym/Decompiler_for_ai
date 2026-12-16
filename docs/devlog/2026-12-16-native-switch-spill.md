# x64 跳表下标在比较前保存到栈槽

[上次循环字段对照](2026-12-16-win64-switch-fields.md)里，Clang 14 的 `-O0` 构建还存在一类未解的间接跳转。以 [613fe24](https://github.com/mxym/Decompiler_for_ai/commit/613fe24ce97324e04d57a413911502a3d27a22df) 为基线，只替换跳表识别模块后，两个构建共 24 个函数全部恢复了分支和默认目标。

## 下标来自哪一次写入

省略帧指针时，`walk_a1_8` 的关键指令如下。地址是本次构建的 RVA。

```asm
1032  mov [rsp], rax
1036  sub rax, 7
103a  ja  10fb
1040  mov rax, [rsp]
1044  lea rcx, [rip+0xcd]
104b  movsxd rax, dword ptr [rcx+rax*4]
104f  add rax, rcx
1052  jmp rax
```

`SUB` 产生的无符号比较标志与 `CMP` 相同。落到 `1040` 时，范围 0 到 7 约束的是减法前的值。减法改变了 RAX，栈槽保留了原值。保留帧指针时，编译器改用 `[rbp-32]`。

- 只接受比较前确实保存过的 32 位或 64 位寄存器。保存至比较之间，同一寄存器的任何部分都不能改写。比较允许 `CMP` 或 `SUB`，上界分支允许 `JA` 或 `JAE`。
- 落入范围后，追溯真正用于寻址的下标。重载必须来自同一宽度、同一基址和位移的固定栈槽。保存至重载之间，拒绝基址变化、重叠写入以及无法排除别名的写入。重载之后再覆盖栈槽不影响已经读取的值。
- 把保存指令纳入路径检查。另一条边若跳过保存指令直接进入比较或重载，只保留能验证的目标。跨越独立跳转的保存与重载仍需另行证明。

原有的内存比较路径也复用这项检查。若先执行 `mov eax, [rax+64]` 再通过 RAX 比较内存，读取本身已经改写地址。若先比较再读取，最后一次读可以覆写地址寄存器。另补齐 `CBW`、`CWDE` 和 `CDQE` 的隐式写入标记。这三条指令分别插在两次地址计算之间时，基线都错误地给出了完整跳表，本次均拒绝。

## 复测

用[生成器](../../tools/bench_native_win_fields.py)产生四种参数位置，每种含 8、12、16 个分支。用 Clang 14 编译目标文件，再用 MinGW 链接。DLL 只作为静态输入。

```sh
python tools/bench_native_win_fields.py generate --dispatch out/guarded-switch
cd out/guarded-switch
for frame in omit-frame-pointer no-omit-frame-pointer
do
    clang --target=x86_64-w64-windows-gnu -ffreestanding -fasynchronous-unwind-tables \
        -O0 -fno-stack-protector -f"$frame" -c ledger.c adjust.c
    x86_64-w64-mingw32-gcc -nostdlib -shared ledger.o adjust.o -Wl,-e,0 -o "$frame.dll"
    printf 'explain walk_a1_8 128\n' | ../../build-linux/dfa "$frame.dll" --session --gpu=off
done
```

基线的 24 个函数都报告间接跳转未解。对本次结果，用 Capstone 从指令中独立取得比较位置、默认边、表地址和间接跳转位置，用 pefile 读取有符号 32 位偏移并加回表地址。逐个查询 `explain 跳转地址[*]` 和 `xref 目标地址`，两个构建各 144 项，全部与原始表项顺序和跳转来源一致，24 个默认目标也一致。

另对[全部 19 个编译组合](2026-12-16-win64-home-inputs.md)的 228 个函数分别查 `fields`、`explain` 和 `function-asm`，每次取 128 行。684 份答复中只有上述两个构建的 72 份有变化。仅替换跳表模块时，两个构建的 `walk_a1_8` 都消除了间接跳转未解的标记，但仍未给出参数字段。字段归属还需要跟踪循环中独立保存的节点指针。

Windows 上的 `test_native_switch_forms.py`、`test_native_switch_matrix.py` 和 `test_native_switch_closure.py` 通过。
