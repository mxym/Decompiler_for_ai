# x64 短函数中的字节减法与无符号比较

基线是 `08f82e3aa6279c05959d2911a0349f819a605408`。本次只改短函数的表达式恢复，不改变字段类型、读写地址或输出格式。

## 原因与改动

- **减法**：两次 `MOVZX` 分别读取并零扩展一个字节，再做 32 位减法。旧表达式沿用字段的有符号声明，把亮度样本中的 `198−63` 显示成了 `−58−63`。新版在减法前明确转换两个字节，保留机器的读序与减法操作数顺序。
- **比较**：短函数读取两个字节，清零 EAX 并写入无符号条件的 `SETcc AL`，返回 32 位的 0 或 1。旧表达式可能把原始字节 `255` 当成 `−1`。新版按实际字节宽度比较，不改字段声明。本次只支持已验证的第一参数先读形式。

## 怎么验证

在 Ubuntu 22.04.5 x86-64 上，用 GCC/G++ 11.4、libstdc++11 头文件、系统 libstdc++.so.6.0.30、CMake 3.22.1、GNU Make 4.3、Python 3.10.12。基线和候选使用独立目录与缓存，**两边都没有兼容补丁**。以下变量分别指向干净的基线／候选 checkout 和新的输出目录。

```sh
set -eu
run_variant() {
  src=$1
  out=$2
  mkdir -p "$out/cache"
  export XDG_CACHE_HOME="$out/cache" DFA_CACHE="$out/cache"
  cmake -S "$src" -B "$out/build" -G 'Unix Makefiles' \
    -DCMAKE_C_COMPILER=/usr/bin/gcc-11 -DCMAKE_CXX_COMPILER=/usr/bin/g++-11 \
    -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
  ctest --test-dir "$out/build" --show-only=json-v1 | python3 -c '
import json, sys
names = {t["name"] for t in json.load(sys.stdin)["tests"]}
assert {"native_stack_inputs", "native_slots", "native_scalar_ssa",
        "native_integer_division", "native_elf_split", "native_query",
        "evidence_views", "native_fields"} <= names, names
'
  cmake --build "$out/build" --parallel 2
  ctest --test-dir "$out/build" -j1 --timeout 60 --no-tests=error --output-on-failure
}
run_variant "$BASE_SRC" "$OUT/base"
run_variant "$TRIAL_SRC" "$OUT/trial"

# 同一份新增测试先用候选程序验证，再确认原版在新断言失败。
entry="$TRIAL_SRC/tests/test_native_stack_inputs.py"
python3 -B -X utf8 "$entry" "$OUT/trial/build/dfa"
if python3 -B -X utf8 "$entry" "$OUT/base/build/dfa" >"$OUT/base-with-new-tests.log" 2>&1; then
  echo '预期基线在新增减法断言失败' >&2
  exit 1
else
  test "$?" -eq 1
fi
grep -F 'assert pe(delta, pair, "", " c3") == fixed' "$OUT/base-with-new-tests.log"
```

`native_stack_inputs` 会生成临时回归样本，无需提交或下载本机 ELF/DLL。`native_leaf_slots.py` 由它导入，不是独立的 CTest。组合版在原版上先遇到减法断言；无符号比较的旧版失败曾在单片诊断中单独记录，不能用前一个断言代替。

## 实测结果

| 同环境 Release | 注册 | 通过 | GPU 跳过 | 失败 |
| --- | ---: | ---: | ---: | ---: |
| 原样主线 | 44 | 42 | 2 | 0 |
| 组合候选 | 44 | 42 | 2 | 0 |

- 冻结的实际亮度样本：`room(63,198)` 的旧解释求值为 `−121`，修正后为 `135`；`fits(63,198)` 由错误的假修正为真。独立静态查询对照保留原始读址 `+12fc/+1300` 与 `+1307/+130c`、两条 8 位读取的顺序和 `@1/@2` 锚点。正确值由独立原生测试确认；未在 Jammy 运行这份冻结样本。
- 较早的独立诊断对照使用基线、两个单片和组合四版：五个函数、三份 ELF/PE 样本，35 对基线／组合答复只改了预期的 6 条解释。汇编、字段和锚点一致；PE 仅静态核对。此项不计入上述洁净构建套件。

代码／测试候选树：`fb04098c23ade1212daa3f8cd23042590954e856`。基线和候选 CLI SHA-256 分别为 `1fef14d45b8301fb8fc844e8a6f6dfb972f3db1974b3c1566c82d34b96ef71fc`、`9c6d3e0e22b121968fa71174bd1b0f1d31afb76aae63cb6413b05a0af5a76cf2`。

## 还缺什么

未扩展到相反的物理读序比较、宽读、有符号条件、后续按字节回绕或分段入口；不推断运行时路径。没有 Windows 执行结果或性能结论。回滚时撤销本 PR 的代码／测试提交即可，日志可以单独撤销。
