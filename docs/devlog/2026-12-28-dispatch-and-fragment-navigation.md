# 2026-12-28 · 片段定位与跳转表下标

旧版中，选中指令内部字节只知道位置无效，需要再查一页汇编。选择跳转表的某一项时，没有表、下标越界和同一项有多个目标都会得到相似的错误。

- 复用函数解码时已有的指令起点。对指令内部、未到达或未验证的位置，最多显示前后各一个距离不超过 32 字节的已解码地址。重叠解码不推断相邻起点，正常查询的输出保持不变。
- 明确选择空隙中的片段时仍从原地址开始。反复查看不同偏移不会把其他猜测提升为已验证的边界。
- 单项查询区分没有表、全表越界、仅超出已恢复部分和多目标。后者列出两个不同的候选地址，避免静默挑选一条路径。

## 回归

本地 Windows x64 Release 运行以下六组，全部通过。

```powershell
ctest --test-dir build -C Release --output-on-failure -R 'native_switch_closure|evidence_views|native_query|native_origin_joins|native_switch_forms|native_transfer_paths'
```

覆盖普通和精简会话、超出常规解码预算的尾部、片段交错查询及不同表基址。手工复查同一个六字节存储指令中间的偏移，explain、decompile、branch、guards、origin 均返回同一对边界。八项表查询第 8 项得到 `case 8 outside 0..7`，第 7 项仍可打开。
