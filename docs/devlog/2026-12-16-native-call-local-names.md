# 直调后分开原参数、返回值和读取临时量

基线 `0b417b6fd82208e432a479eea2f2c2a342f50949`。在 [Win64 计价回归](../../tests/test_native_fields.py) 中，只把调用者参数从 `bill` 改名为 `v0`，原来的 `explain net` 就像在从一个整数返回值取字段：

```text
v0 = total(v0)
v1 = v0->paid
return (v1 >= v0 ? 0 : u32(v0 - v1))
```

`+1014` 的直接调用返回 EAX，目标读取但不改写 RCX。`+1019` 先按调用前的 RCX 从偏移 20 处读 32 位，再写 ECX。这里有三个值，不是两个。现在同一条查询给出：

```text
v1 = total(v0)
v2 = v0->paid
return (v2 >= v1 ? 0 : u32(v1 - v2))
```

## 原因与改动

[call_result](../../src/core/native_call.cpp) 约定 `v0` 表示结果，[整数求值器](../../src/core/native_leaf.cpp) 以 `v1` 起记有序读取。稍后用参数名替换 `arg1` 才产生重名。新的[名称分配](../../src/core/native_function.cpp)仅在这个投影已经成功、非混排整数参数和生成的局部名确实重名时生效。按原绑定顺序跳过参数和目标名，在代入字段名、参数名和注释之前一次改完临时标识符。调用目标的拼写单独保留，不在最终伪代码里搜索替换。不重扫二进制，不增加被调函数查询或全局索引。

## 怎么验证

Ubuntu 22.04.5 x86-64，G++ 11.4.0，CMake 3.22.1，Unix Makefiles，Release。分别在基线和候选源码目录构建两个独立目录，使用同一份候选测试：

```sh
cmake -S "$BASE" -B "$OLD" -G "Unix Makefiles" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake -S "$CANDIDATE" -B "$NEW" -G "Unix Makefiles" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake --build "$OLD" --parallel 2
cmake --build "$NEW" --parallel 2
python3 -B -X utf8 "$CANDIDATE/tests/test_native_fields.py" "$OLD/dfa"
ctest --test-dir "$NEW" -R '^native_fields$' --no-tests=error --output-on-failure
```

旧命令预期在 `net(Invoice* v0)` 的首个新名称断言处失败。这里给出独立全新构建步骤；本次实际复用同基线的产物，核对 83 个对象的依赖、哈希和编译命令，只重编 `native_function.cpp` 并重新链接。仅跑 55 项中的 `native_fields`，通过，单项显示 0.70 秒、CTest 合计 0.71 秒，不是查询耗时。

## 实测与限制

- 仓库合成 PE，1,048 字节。CPU 模式，原版、候选各一次独立进程与空缓存，静态 `--explain=net --project=v0.dfa --json --json-errors --gpu=off`；仅比较调用者名为 `v0` 的版本。两份 JSON 含行尾换行均 179 字节，正文均 65 字节。普通首页仍以 `+1014` 合成一组，作用域、返回宽度和条件不变。
- 定向回归另验 `v1`（最后一次使用后重名，仅有歧义）、`v10`、`bill`、名为 `arg1` 或 `v1` 的目标和同名字段。双向先查 `explain` 或 `decompile`，按一行翻页，第二行及 `asm @1 1` 仍指向 `+1019`；`fields` 保留原 32 位读取，`function-asm` 行不变。
- 不处理混合寄存器签名、含额外括号的目标或不满足原投影条件的函数，也不单独重写只有目标名和临时量相同的情况。这是展示身份修正，未在自然程序上统计频率、延迟或 token，不代表全套测试。
