# 2026-12-17 · ELF 标量文件值迁到合并后的主线

普通 `explain` 对已核实的只读标量加载补一条文件值注释，原来的内存操作数保留。识别出同一基本块内确实以 f32/f64 消费该值才附注，不能把位掩码、未验证的地址或运行时数值当成常量。紧凑会话、`decompile` 和原始汇编不加这条注释。

从旧验证分支迁到 `a1207927c76d3f1615370b4176784d6bcc5d1ba4`，6 个文件的新增/删除内容逐字相同；仅重新定位合并 #11 后 `native_function.cpp` 的上下文，不叠 #10 或另一个栈读取补丁。两版都只在本地用了同一行 GCC14 `handlers{}` 构造兼容处理；不把这个构建称为无兼容行的主线，也不把该行带入 PR。

| 无调试无 Project，普通默认首答 | 实际读取 → 已证文件值 | A → B JSON |
|---|---|---:|
| SciPy 1.15.3，入口 +75470 | +7547c 读 `image+0x12aab0` f64：0.5040830082644554；+75484 读 `image+0x129e20` f64：0.3 | 426 → 471 B |
| GNU Fortran 运行库，入口 +2ab800 | +2ab824 读 `image+0x2d3354` f32：0.46875 | 371 → 390 B |
| GNU `libgcc_s.so.1`，`__divdc3`，入口 +6e20，独立验证 | +6e58 读 `image+0x27250` f64：0.5 | 327 → 342 B |

SciPy 和 Fortran 这三次访问的指令编码长度都是 8 字节；实际内存读宽分别为 8、8、4 字节。按 RIP 位移和 ELF 的 LOAD 映射独立核对原址、原始字节和只读区，两库的 RELA 表分别有 253、717 条已识别写入，均在各自独立 RW 文件映射，不与这些读区重叠。未知/重叠的重定位表、可写或越界数据、负零、次正规数、Inf 和 NaN 保持原读地址，不附文件值。注释只表示文件中这几个字节，不声称运行时仍相同。

SciPy 与 Fortran 的 A/B 分别逐字匹配各自早期两份答复；三条注释以外，比较方向、组锚、`next_skip=11` 和原始读式不变。迁移后的 B 紧凑首答单独核对为 418/367 字节，均保留原读式、没有附注。第三库的紧凑首答 319 字节，A/B 逐字一致。所有字节数含末尾 LF，不是 token 或查询时延。真实输入只当数据读取，没有执行。

## 定向回归与回滚

```sh
ctest --test-dir "$B_BUILD" -R '^native_(elf|elf_exits|elf_split|callsite)$' \
  --no-tests=error --output-on-failure --output-junit "$B_BUILD/targeted.xml"
```

本次 B 合计 4/4，0 失败、0 跳过，JUnit SHA-256 `479369042321cb3b7b391568067ef9d6f8cb90d9a6448145fabceb90c0c2b711`；先前另一基座的 52/55 不计在这里。没有重新估计冷/热性能或全部 ELF 覆盖率。

- 产品源码/测试树 `c2a7b320cf4285246f6a6d47308405f7556c71ea`；含同一兼容行测试树 `e163f6eeed43c008c624e25b8f68130cf311c3d6`。
- A CLI SHA-256 `dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`；B `33807015fee117b9035b27b984b2a605925b4620b14bc13238206f91fd723ccb`。
- 只回退本次 6 路径的提交即可，不回退 #9、#11，也不改本地兼容行。

复现查询：对表中每个 ELF/入口执行 `"$DFA" "$ELF" --explain="$ENTRY" --json --gpu=off`；紧凑版向 `"$DFA" "$ELF" --session-compact --gpu=off` 发送 `explain rva:$ENTRY`。输入 SHA-256：SciPy `14ef6cb661668f8a3625ab5c428712d7fb5669fcc8856a295a86536a11edf4ad`、Fortran `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127`、GNU `30c61ab012a4241bed033725a09b61f5fdd3bb7df95ee852d0b096520524c7af`。不执行这些 ELF。
