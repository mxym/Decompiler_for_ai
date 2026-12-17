# 文件字节范围可复制两端的搜索地址

搜索给出的 `str:` 和 `wstr:` 是文件字节偏移。旧版只允许它们做范围起点，终点必须改成 `off:`。现在只在文件域同等解析三个前缀；终点仍不含、仍校验顺序和文件范围，不猜字符长度，也不混入 RVA。

合成普通 PE 的紧凑会话中，`bytes str:0x200..str:0x208 8` 从错误变为原始八个文件字节，原 `off:` 对照不变。登记测试用普通和紧凑会话核对 str/wstr/off、分页 `next`、反向和混用 RVA 拒绝；未新宣称对全部越界形状做实测。

同一 `a120792` 基线与候选均以 Debian 13 x86-64、GCC 14.2、CMake 3.31.8 构建，使用同一单行构建兼容改动（另见 #12；不随本提交）。合并候选的 `native_query`、`evidence_views`、`search_ranges` 共 3/3，无跳过。JUnit SHA-256 `8d3fb5f7dc214628a4d3fb9b56ff7d189a15f2589125901d5f3326e95a4328bf`；候选 CLI SHA-256 `6cce1a3e86e9ef59f7662876d6e57736ed47bc9ea6cbe45e9c512148f4bd4808`。未执行输入程序或测量性能。
```sh
ctest --test-dir "$BUILD" -R '^(native_query|evidence_views|search_ranges)$' --no-tests=error --output-on-failure
```

回退 `native_query.cpp` 的这项修改及相应测试即可恢复旧语法。
