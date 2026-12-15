# `explain` 首屏的多行跳表摘要

对照 [13911f5](https://github.com/mxym/Decompiler_for_ai/commit/13911f59df3df890a5040721955868f2b099fb3c)。[增加跳表覆盖](2026-12-15-native-pointer-switch.md) 后，中等长度的映射常占去首屏的大半，地址仍需逐项保留以便核对。

## 原因与改动

仅在默认首屏放不下完整正文、尚无其他提纲、多行映射从首屏中途开始时，把跳转点、下标范围、目标数和已知默认分支归为一行。相同数目的下标和目标只写一次。可能的跳表和部分槽位保留提示。首屏游标只计入实际显示的正文，`next` 从第一项映射开始。指定行数和 `decompile` 保留原有视图。

## 怎么验证

```sh
ctest --test-dir build-linux -R 'native_outline|native_switch_forms|evidence_views' --output-on-failure
printf 'explain rva:212c0e0\nnext\nexplain rva:212c0e0\nexplain @1[*] 128\n' | ./build-linux/dfa /usr/bin/node --session --gpu=off
```

Node 的版本和地址沿用[上一批真实样本](2026-12-15-native-pointer-switch.md#真实程序)。其他版本可用 [25 槽 8 目标的独立用例](../../tests/test_native_outline.py)。对每个文件开一次会话，对每个入口先查默认 `explain`，再查 128 行。Windows MSVC Release，单轮，普通和紧凑会话分开，按 `o200k_base` 统计整条 JSON，不计行尾换行。

## 实测结果

| 样本 | 默认首屏 token 总量 | 缩短的函数 |
| --- | ---: | ---: |
| Node、cc1plus、Python 的 3,591 个跳表候选函数 | 516,137 → 461,663 | 347 |
| 同一批，紧凑会话 | 499,924 → 445,491 | 347 |
| Windows PE 的 238,772 个函数，普通会话 | 33,249,894 → 33,186,391 | 427 |

Node 示例从 747 降至 87。表内各组都没有变长或新增截断。Windows 大样本的旧记录在默认查询之间穿插其他视图，新版只读默认页，另用同序列检查了变化的页面。

- 普通和紧凑模式各对 347 个 ELF、427 个 PE 的新首屏正文、续页和显式 12、128 行结果，与基线对应的行数和偏移逐条核对。ELF 每种模式展开 17,297 个槽位，首、中、末共 1,041 次点选与映射一致，347 次越界访问均报错。
- 另取 [14,480 个混合样本](2026-12-15-native-session-reuse.md) 检查原查询顺序，两种会话各缩短 40 个首屏。4,096 行 `explain` 无差异。普通会话的 `calls`、`function-asm`、`fields` 和 `decompile` 无差异。Windows 全套 CTest 44 项、Linux 43 项均通过。

## 还缺什么

跳表候选集普通会话少了 10.6%，Windows 大样本只少了 0.19%。成本下降集中在多行跳表。跳表在第二页以后、函数序言占去大量行数的情况仍需另行处理。本次未测延迟收益。
