# 把函数入口的保存操作收拢到一行

对照 [08f82e3](https://github.com/mxym/Decompiler_for_ai/commit/08f82e3aa6279c05959d2911a0349f819a605408)。有些函数的默认 12 行只显示了栈帧建立和参数复制。以 cc1plus 的 `explain c225a0` 为例，原来要翻页才能看到第一条判断。现在第一页就能读到 `if (r9) goto Lc22d00`。

## 原因与改动

- 编译器常把非易失寄存器的保存和参数复制交错排列。`explain` 在直线入口把保存按原顺序列出，保留赋值的顺序和各自地址。合并时不会越过栈引用、内存读写、后续要保存的寄存器的覆盖写或内部入口。遇到项目注释也保留原布局。
- `enter 0` 表示 `push rbp` 和 `rbp=rsp`，后续栈调整仍单独列出。完整的 `decompile` 和 `function-asm` 保持原样。
- 初次实验只收拢保存操作，补满 12 行使 [ELF 跳表专项](./2026-12-15-native-pointer-switch.md) 的首屏总量从 469,745 增至 488,235 个 token。改为保留原先已显示的正文，用空余行显示第一个判断或调用，能容纳时再显示分支中的第一条操作。默认页可以提前结束，按实际行数翻页。显式行数不受影响。

## 怎么验证

Windows x64，MSVC Release，普通会话，按 o200k_base 统计首条 JSON，不含末尾换行。`bench_native_context.py` 的 `first_page_flow` 统计可见的条件、跳转、循环、分派或调用关键词。单独返回、注释式的环路导航和其他提示可能不计入。它只能衡量首屏可读性的一部分，不能证明控制流正确。

```sh
python3 tests/test_native_frame.py ./build-linux/dfa
python3 tools/bench_native_context.py ./build-linux/dfa sample.exe --session --per-range 92
ctest --test-dir build-linux --output-on-failure
ctest --test-dir build-msvc -C Release --output-on-failure
```

两版使用相同地址。专项地址由 `tools/bench_native_elf_splits.py` 中的 `Image.sample()` 选出。另用[混合组](./2026-12-15-native-session-reuse.md)和[Windows 大样本](./2026-12-15-native-switch-preview.md)检查其他程序。对于每个地址，先查默认 `explain`，统计有关键词的函数数和首屏总 token。下表中每组都没有发现旧版有关键词而新版完全没有的函数。

| 样本 | 有关键词的首屏 | 首屏 token 总量 | 变化 |
|---|---:|---:|---:|
| 3,591 个 ELF 跳表候选 | 2,605 → 2,978 | 469,745 → 472,623 | +0.61% |
| 14,480 个混合函数 | 11,002 → 11,174 | 1,986,816 → 1,990,868 | +0.20% |
| 238,772 个 Windows 函数 | 214,068 → 214,109 | 33,186,391 → 33,180,664 | −0.017% |

对各组发生变化的 1,666、1,108、1,537 个函数，另外用 Capstone 核对合并时跨过的指令、寄存器读写和保存顺序。还原 `enter 0` 并分离 `push` 列表后，完整正文的其他行一致，分别减少 11,047、4,598、7,480 个正文 token。普通和紧凑模式的默认页、续页与显式指定行数和起点的页一致。三组有重复样本，不能相加计算独立覆盖率。

构造测试覆盖低 8 位写、读取栈内容、取栈地址、帧指针相对寻址、内部跳转、项目注释和地址回查。Windows 45 项、Linux 44 项全部通过。

按[上一项实验](./2026-12-16-elf-branch-calls.md)的六项查询顺序，另测三轮热缓存下的端到端耗时。专项组默认 `explain` 的 P95 中位数为 2.919 → 2.961 ms，混合组为 2.307 → 2.283 ms。全部六项的同轮总耗时变化中位数分别是 +0.57% 和 −0.15%，没有稳定的提速。

## 还缺什么

提升靠前的场景是交错保存的 ELF 函数。Windows 大样本原来已有很多连续的寄存器保存，首屏改善很少。栈地址作为参数、栈内存的真实读写、复杂分支仍会占用多行。
