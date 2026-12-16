# 局部掩码与可观察的入口寄存器

部分写后仍留在寄存器中的入口字节，如果在 AND 或 TEST 中被另一操作数保证为零的位完全掩去，就不会影响结果或标志。目标输入分析只在掩码覆盖全部重叠的旧入口字节时略过这次数据读取。只要某个旧位仍可影响结果，原有读取宽度继续有效。

局部已知零位来自立即值、普通复制、零扩展、32 位写入、自清零、SETcc 与整数逻辑操作。部分写按低字节或高字节别名更新。条件写使该寄存器的零位证明失效，隐含写同样检查已解码的操作数。新分支入口和调用之后从未知位开始。内存地址继续按原操作参与分析，原机器读写、控制流边和调用页留在原处。该证明在已有的指令遍历中完成。

Ghidra 的 p-code 局部传播计算可能非零位，随后从输出传播消费到输入。常量 AND 可限制消费位，两端可能非零位完全不相交时也可证明输出为零。这里用同样的位依赖关系判断 x86 已解出的 AND 和 TEST。[非零位传播](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/op.cc#L530-L580) [消费传播](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/coreaction.cc#L3696-L3724) [AND 局部规则](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/ruleaction.cc#L275-L312)

`501de6c` 为独立对照基准。手工构造的 15 类夹具分别核对直达与再次转交，涵盖标志、AH、隐含写、条件写、符号扩展、64 位输入和回边。五处真实机器调用的定向复核中，原 E8、目标和两个有效位置的表达保持一致，额外的第三位置消失。具名开发库严格 1128／宽 1724，实际剥名严格 495／宽 630，两版一致。公开两个 336 条 PE 查询组的正文哈希一致，逐请求时间和 221.20→221.92ms、432.29→434.89ms。
