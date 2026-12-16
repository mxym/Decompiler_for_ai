# 直接调用前后，同一个寄存器可能是两个值

普通 `explain` 现在能回答两个问题：压栈时 RSI 里是谁？紧跟调用的那次读取，用的是哪一刻的 RAX？两处都只补充物理证据，不从这些读数推断源代码的参数顺序。

| 独立观察 | 原先 | 现在 |
| --- | --- | --- |
| PUSH 读的是随后被覆盖的 RSI | `push rsi` | `push tail@rsi` |
| CALL 后下一条指令读取内存，再覆盖 RAX | `rax=[rax+8]` | `rax=mem64[rax@10e8+8]` |

`tail@rsi` 的 `@` 后是实际寄存器，前面是压栈时已知的输入名，不表示栈参数序号，也不证明被调方读取了它。`rax@10e8` 沿用[返回记录字段](../../src/core/native_layout.cpp)的记法：如果控制流正常返回，取位于 `+0x10e8` 的 CALL **之后**的物理 RAX。这里 `@` 后是十六进制的调用点 RVA，不是被调函数或读取指令的地址；`+8` 是十进制字节偏移。两种 `@` 均不是会话行号。这里没有再次调用函数，也没有证明 RAX 与调用前的哪个值相同，或它是某种类型的返回值。

## 怎样保留证据

- [单条 PUSH](../../src/core/native_function.cpp)：原来只拼寄存器字符串。现在仅在 SysV ELF 的已验证混合输入中，要求此处的读名与同一整数寄存器上的参数名、64 位宽度都一致。寄存器已重用、名字冲突、来源或位置无法确认时不补名。成组 PUSH 和 POP 不变。
- **调用后读取**：只处理紧邻直接近调用、单独成行的 `mov reg64,[rax+常量]`。同时核对展示行和解码指令，CALL 可能在多条准备指令的行尾，不能把行首当作 CALL 地址。保留原来两行、访存位宽和顺序。限定已知函数边界、完整无分支的已解码范围；索引变量、已有字段名、标签、已知的其它入口、窄读、部分覆盖、旁路等均不补注。不能据此排除区间外未知入口。
- 后一项在选择分页和汇编回退之后才展示，既不改缓存行，也不为此查看被调函数。只要分页从读取行开始，仍能用完整行号取前一行验证。两项均不改 `decompile` 或汇编路径。调用后的标注不用于简写会话；PUSH 没有额外排除简写会话。以下实测只覆盖普通会话。

## 回归和复现

Ubuntu 22.04.5 x86-64、GCC/G++ 11.4、CMake 3.22.1、GNU Make 4.3、Python 3.10.12、Release。基线为 `0b417b6fd82208e432a479eea2f2c2a342f50949`。两个独立候选各自用同一份新增测试先验证原版失败，再测改后版本。注册清单均为 55 项，每次只重编 83 个对象中的 `native_function.cpp.o`，归档成员和 CLI 用哈希核实。

| [native_call_inputs](../../tests/test_native_call_inputs.py) | 原版实际观察 | 独立候选 CTest |
| --- | --- | --- |
| 单条 PUSH（树 `ffcc8888`） | `+1020` 为 `push rsi`，下一行已写 `call discount [rsi=base]` | 1/1，0.36 s |
| 调用后读取（树 `ce506b54`） | ELF 的 `call add_tax [rsi=entry.rdi,rdi=rsp]` 后仍是 `rax=[rax+8]` | 1/1，0.43 s |

前者验证 RDI 变体、原五条指令的地址、清零或重用、32 位参数、冲突位置、无调试信息及成组推入和弹出。后者验证 ELF 的 `+105a` 调用与 `+105f` 读取，PE 的 `+101c` 调用与 `+1021` 读取。首次单独选择读取行、从上一行执行 `next`、`asm @1`、完整视图与重复查询均检查原证据；另有 RSP 基址、32 位加载、AL 或 RAX 重写和可绕过调用的路径。

两个改动以任一顺序应用，代码和测试都得到同一棵树 `b5fda13b233b9552c7708dbc2179b9192e081bbe`（不含本文）。合并后再次运行同一个注册项，两个回归都通过，仅运行了 55 个注册项中的 1 项，单项 0.36 s、CTest 共 0.37 s。复用上一轮已验证的对象文件，编译命令和注册清单逐字一致，仅 `native_function.cpp.o` 需要重编；这次没有重跑基线。

下列命令可用两个独立源码目录复现，`base` 指向基线、`candidate` 指向待测版本。测试只静态查询，不执行输入程序。

```sh
for src in "$base" "$candidate"; do
  cmake -S "$src" -B "$src/build" -G 'Unix Makefiles' \
    -DCMAKE_C_COMPILER=gcc-11 -DCMAKE_CXX_COMPILER=g++-11 \
    -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
  cmake --build "$src/build" --parallel 2
  ctest --test-dir "$src/build" --show-only=json-v1
done
# 基线预期失败；合并脚本遇到第一个 PUSH 断言即停止，不是两次独立红灯。
python3.10 -B -X utf8 "$candidate/tests/test_native_call_inputs.py" "$base/build/dfa"
ctest --test-dir "$candidate/build" -R '^native_call_inputs$' \
  --no-tests=error --output-on-failure
```

## 编译器生成的对照

同一个自写数值 ELF 的两个包装函数，不是两套程序。GCC 14.2 以 `-O2 -g -gdwarf-5 -fno-lto -fPIC -shared -nostdlib` 编译，ELF 的 SHA-256 为 `c5199d5700b4335ef4e067a40080c96f4eeaced898a794c9ad7485b1c267cb37`。两者输入均为 `u64* src, f64 gain, u64 tail`，传递输入和四个整数常量，一个辅助函数按值返回三个 u64，另一个写入显式缓冲区。源程序用来建立对照，不把这些类型作为工具自动识别的结论。输入文件不随仓库提交；上面的仓库测试无需该文件，下面的查询命令仅说明原实验方法。

用独立缓存、CPU 模式、每会话一条命令分别比较原版、两个独立改动和合并版。下表每格为 **正文 / 完整 stdout** 的 UTF-8 字节数，正文是解析后的 `lines[0].text`，stdout 计末尾换行。

```sh
for name in meter_value meter_into; do
  cache=$(mktemp -d)
  printf 'explain sym:%s\n' "$name" | DFA_CACHE="$cache" XDG_CACHE_HOME="$cache" DEBUGINFOD_URLS='' "$DFA" meter.so --session --gpu=off
done
```

| 入口 | 原版 | 仅 PUSH | 仅调用后读取 | 合并实测 |
| --- | ---: | ---: | ---: | ---: |
| `meter_value`（+1080） | 125 / 264 | 130 / 269 | 125 / 264 | 130 / 269 |
| `meter_into`（+10c0） | 123 / 261 | 128 / 266 | 133 / 271 | 138 / 276 |

在 `+10a1` 和 `+10e1` 先压入 RSI，随后才用 RDI 覆盖它。仅 PUSH 版本两次都只增加 `tail@`。`+10a8` 调用后的 `+10ad` 读取 `[rsp+24]`，与 RAX 无关，第二项单独应用时整条回复不变。`+10e8` 调用后的 `+10ed` 则读取 `[rax+8]`，第二项只改这一行。合并版另起两次会话，各查一次，均正常退出；与原版逐字比对，只有上面对应的改动，没有重排。每条回复只有一组文本，`lines[0].rva` 仍为 `+1080` 或 `+10c0`，组内 12 行顺序、作用域和 `limited:false` 均保持不变。上面的 PUSH、CALL、MOV 地址来自独立指令记录，并非普通页中每条语句都有单独的锚点。

未测自然语料覆盖率、冷启动、热查询、P95、内存或模型 token。上述秒数是测试墙钟，不是响应延迟；未跑全套测试或 Windows 本机测试。两个显示分支和对应测试可分别撤回，不改缓存格式、依赖或命令行开关。
