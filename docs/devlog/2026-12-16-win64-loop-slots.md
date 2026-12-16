# Win64 链表循环里第一次读取栈上的节点指针

以 [613fe24](https://github.com/mxym/Decompiler_for_ai/commit/613fe24ce97324e04d57a413911502a3d27a22df) 为基线。[上次的首轮分析](2026-12-16-win64-switch-fields.md)能在寄存器里找到第一个节点，但栈槽分析仍把所有轮次合并。未优化构建常把输入指针保存在栈上，执行 `p = p->next` 时用新指针覆盖同一个位置。这会让第一轮读取的标签、分支值和链接一起消失。

## 再次到达循环头的边

以 GCC 的 `walk_a1_8` 为例。函数先保存 RCX，然后直接跳到循环体之后的空指针判断。判断成功才向低地址跳到循环体。更新栈槽后，顺序执行又会走到同一判断。按地址大小过滤跳转会把首次进入循环的路径一起删掉。

寄存器分析已从真实入口计算支配关系。若目标块支配来源块，执行这条边时必定已经到过目标。现在记录这类边两端的指令地址，包括自然落入下一块的情况。仅在 `fields` 的首轮分析中，栈槽求解也跳过这些边。其他前驱仍须逐一合并，跳表的不同分支和默认分支也都参与。

该补充只用于有有效展开信息、范围明确、控制流完整且无调用的 Win64 函数。栈槽内容仍从实际保存指令开始追踪。不同来源、部分覆盖、地址外传以及可能别名的写入都会影响后续读取。首轮分析不假设参数预留槽完好。常规分析仍要求跨轮次成立，首轮证据单列为 `(first pass)`。

## 静态复测

用[生成器](../../tools/bench_native_win_fields.py)和[编译选项](2026-12-16-win64-home-inputs.md)复测，DLL 只作静态输入。例如在 MinGW 环境下可生成比较链样本。

```sh
python tools/bench_native_win_fields.py generate --dispatch out/walk-slots
cd out/walk-slots
x86_64-w64-mingw32-gcc -O0 -fomit-frame-pointer -fno-stack-protector -nostdlib -shared ledger.c adjust.c -Wl,-e,0 -o walk.dll
python ../../tools/bench_native_win_fields.py check --dispatch ../../build-linux/dfa walk.dll
```

- MSVC 14.50 的 `/Od` 和 GCC 15.2 的两种 `-O0` 构建，后者分别省略和保留帧指针。共 36 个函数，基线结果为空，本次匹配 504 项。
- Clang 14 的两种 `-O0` 构建还依赖[栈上跳表下标的恢复](2026-12-16-native-switch-spill.md)。合并后另有 24 个函数匹配 336 项。
- 这五个构建的 840 项均标为 `(first pass)`，没有额外行。先查 `explain` 和 `function-asm` 再查 `fields`，结果一致。各分支的字段表示可能访问的集合，一次执行只会选择其中一条路径。

另对照普通组 19 个构建的 5,472 份 `fields` 答复。5,448 份逐项相同。GCC 的两种 `-O0` 构建各有 12 个 `rotate_*_64` 函数改变了首个写入的标记。第一次写入之前，保存的输入仍然有效，因此写入改标 `(first pass)`。写入本身可能覆盖另一个参数的预留槽，后续读取仍标 `(if saved args intact)`。其余内容均相同。

[合成用例](../../tests/test_native_fields.py)还覆盖循环的额外入口、写回前后的对象归属、单一分支破坏槽位末字节、相邻槽位写入、别名、调用和缺失展开信息。检查了分页和查询顺序。
