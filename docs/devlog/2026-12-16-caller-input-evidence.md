# 调用点的输入证据与宽度

调用前的写入和被调方读取是两种证据。后者给出实际使用的寄存器和宽度。可信链接符号可能还编码了被函数体忽略的位置。只有在调用点的每条已知路径都能追到足够宽的实际写入，这种位置才可加入完整的调用表达式。未闭合的布局保留原有调用和寄存器证据。已闭合的匿名整数布局可以显示为 `sub_1010(9,edx)`，其中 `edx` 仍是机器寄存器。

## 对照实现

Ghidra 先对调用输入逐项做祖先检查，再根据使用情况将候选标为活动、非活动或排除。其中栈槽先接受本地别名与栈范围检查。条件路径上的试探结果可以在后续重新检查。`AncestorRealistic` 回溯复制和切片，在间接定义遇到调用覆盖时终止，在汇合处综合各前驱的结果。`ancestorOpUse` 另外沿赋值传播检查使用者。DFA 的调用点回查在被调方要求调用点补足定义时启动。它检查需求字节、显式复制、实际触及的隐含操作数、调用覆盖和控制流前驱。调用覆盖、走到未定义路径以及超过查询预算都会使该位置缺少证据。只读指令允许继续追溯仍然有效的定义。 [试探状态与复查](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/fspec.cc#L5196-L5285) [定义与汇合](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/funcdata_varnode.cc#L1879-L2189)

Ghidra 的 `fillinMap` 先按资源组匹配，再处理互斥位置和跨槽填补。Win64 的前四个位置各有一个整数和浮点寄存器互斥组。SysV 的整数和浮点资源分别排序。DFA 保留证据的实际槽位，单独读取 RDX 无法推出 RCX 的值或出现位置。在缺少可信签名时，邻近的额外参数寄存器设置、Win64 的传出栈写入与 SysV 的 AL 计数也会限制完整调用表达式。对已核对的固定整数布局，可能的对象或结果存储位置只占据下一个整型位置。传给有效寄存器位置的栈上临时对象保留自己的地址和写入顺序。 [布局规则](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/fspec.cc#L1186-L1212) [Win64 资源组](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Processors/x86/data/languages/x86-64-win.cspec#L42-L81) [SysV 参数资源](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Processors/x86/data/languages/x86-64-gcc.cspec#L31-L88)

C++ 嵌套名可能同时对应静态函数和实例方法。调用点用 RDX 计算 RCX 时，RDX 仍可同时作为实例方法的显式实参。该值继续到达调用且目标保留这个输入时，保留两种布局的物理证据。若目标在每条路径上都完整覆盖这个可选位置，且退出或转交前没有保留原值的副本，就可以显示实际读到的寄存器位置。目标正文不完整仍可能需要核对邻近准备。中间调用可覆盖易失寄存器的旧准备，后续设置另行检查。

## 输出与验证

- 两条分支分别写入 `edx` 时可以显示 `fee(9,edx)`。其中一条分支缺失写入、提前设置的位置被另一次调用覆盖，或 `cdq` 隐式改写 EDX 时，保留原调用。设置 DH 不足以证明 DL 的输入。
- 两次按反序装载的值保持从 `[rbx+8]` 到 `[rbx+4]` 的执行顺序。`explain` 保留顺序后列出 `sub_1010(ecx,edx)`。`decompile` 继续提供原始写入、各自的读宽度和地址。
- 多步运算可以组成 `esi=sub_1010(9,u32((edi * 3) + 5)).eax`。具名版本在同一行保留目标地址，`.eax` 描述调用后读取的 32 位寄存器。针对同一目标，后一个调用仍独立检查本次准备。冷分页、从当前行打开汇编，以及交替请求长短视图均测试了调用锚点。
- 定宽求值复用了 `register_literal`。相同常量沿两个分支到达时可直接进实参，同一物理寄存器的原有活写仍保留。非紧邻立即数可以跨过独立存储。调用覆盖、地址计算和可观察内存读保留在原处。重复的部分布局只在调用点带来常量或独有的准备证据时追加提示。
- x86-64 的整型低 32 位写入也会清除同一寄存器的高 32 位。物理快照已有 `edx=0` 时，省去复述同一值的 `[in rdx]`。`dx` 或 `dl` 的写入仍可能需要交代完整 `rdx` 被读取。
- 条件中的首个 DLL 限定调用用括号包住实际值，例如 `!(ucrtbase.dll!memcmp(rcx,rdx,r8).eax)`。同一跳板的后续条件保留目标地址并缩短 DLL 限定。同名而不同地址的跳板各有自己的首次完整显示。
- 调试入口检查区分确无声明和记录冲突或损坏。已有匹配签名可给调用点提供名称。匿名目标没有记录时可以使用实际寄存器读取。坏记录不会借启发式恢复成一个已命名或完整的调用。
- DWARF 地址索引按编译单元分组。生成器可以给不含代码的单元写出明确的空记录。地址未命中时，已有有界根扫描核对空记录、未索引单元和同一单元内遗漏的范围。按已核实的补充范围读取实际声明。只有覆盖可核且目标确实未命中时才使用机器证据。读取失败、截断和相互重叠的覆盖保留不确定状态。一个只有运行库启动 DWARF 的 GCC 测试映像恢复了五个模板调用的实参，未读浮点实参的调用仍保留机器形式。 [DWARF 5 § 6.1.2](https://dwarfstd.org/doc/DWARF5.pdf#page=165) [空地址记录讨论](https://dwarfstd.org/issues/100430.2.html)
- 返回表达式和标量图使用同一调用 ABI 检查。某个模板函数只读取 ECX 时，已编码但未读的第二个浮点或整数参数依然影响调用能否写成单参表达式。机器码完备的同构匿名短叶依然可以展示已观察到的位置。详细页和原始 E8 保留调用原址。
- 明确编码的实参在正文只读低位时仍保留其声明宽度。无编码实参保持已知写入的位宽。若只能证明低位值而无法证明完整提交值，显示原物理寄存器。`R8D=0xffffffff` 作为宽度 32 的实参保留 `-1` 或同位宽位模式。原先针对低 16 位的裁剪会产生值 65535。
- 不完整调用在有具体常量、新的定义证据或实际宽度差时追加 `[in]`。例如 `[r8b=1] [in r8d]` 仍保留，因为低 8 位写入没有定义全部低 32 位。同源三库对照减少 3,787 个正文 token，可见的有序调用数不变。
- 同一确切地址的重复析构调用省略类和命名空间前缀，保留 `~Sale`、实际对象偏移和目标地址。不同地址的同名析构分别保留首次限定名。公共开发对照中的一处 63 次析构序列从 1,863 减至 1,243 个正文 token。
- `explain` 的整页选型同时估计物理快照和带实参信息的显示，采用较短的估计。选型比较正文成本，混合视图的说明仍在 `scope`。四个退回整页汇编的 Linux 样例恢复混合解释。

函数边界已知时，另一路缺少完整控制流并不妨碍读取当前合法直调指令及已闭合的目标布局。这类调用显示实际 ABI 寄存器。目标有界但正文仍有未查到的字节时，目标侧须先排除其前沿可能携带的额外整型和向量来源。调用侧还须验证从私有栈分配到该 CALL 的连续指令，以及所有可见的出站写。第二个栈参数存在而第一槽空缺时也要保留物理写法。断点后仍有未解码字节、另有入口、重叠解码、还需补齐的调用点定义或未核实的目标布局时同样保留物理写法。跨指令移动与常量求值仍要求调用方的相关路径完整。

Win64 的运行时范围有时结束于仍可顺序执行的填充指令。对主范围内独立的 CALL，核对从范围结尾到另一个独立运行时入口之间的指令。确认填充中没有跳转，并核对调用点的已知入边及额外 ABI 槽之后，已闭合的布局可显示为 `Bill::subtotal(ecx,edx,r8d,r9d) /* +0x1010 */`。正文仍保留原赋值、部分覆盖标记和顺序执行端点。夹缝或下一入口有可能回到当前代码的转移、缺少真实字节、CALL 可从其它入口直接到达、栈位置跨越栈指针恢复或存在额外栈写时，维持机器调用。独立对照在 63 个这种边界的调用点恢复 54 个有序显示，全部保留原部分覆盖说明和汇编地址。三库 2,321 个开发入口在启停对照中输出一致。

已独立核对的调用点可以用同一定宽求值器读取直线内的上游定义。额外入口、分支、另一条 CALL 或不够宽的覆盖在该位置留下物理寄存器。省写只作用于实参表达式，原赋值和行地址均保留。

调用方的相关前驱较多时，额外寄存器位置的核对可能先耗尽单次 24 步。已闭合调用方范围和已编码整数布局可以使用函数内尚未分配的额度。首次耗尽时先为后面所有可能查询的 CALL 留足原有额度，同一个查询继续原有遍历。单次最多 64 步，每函数的 1,024 步上限不变。原 33 个耗尽点有 16 个恢复有序显示，涉及 11 个目标。有真实额外寄存器写的路径维持物理调用。6 个公开 PE 的 432 个中等大小入口在启停对照中输出一致。

隔着无关存储的寄存器搬运可以按需进入同一调用列表。逐项检查源和目的寄存器、隐含操作数、标志、控制流入口和调用后的读。独立存储仍在原位置，内存读取会截断这项合并。调用行锚定实际 CALL，原赋值仍可用 `decompile` 查看。三库 2,321 个开发入口的启停对照中，291 个函数正文变短，正文总计由 1,539,770 减至 1,536,454 个 o200k_base token。反序执行的首次查询对照中未看到 P95 增加。

这些回归使用带独立函数边界的最小 PE 输入，仅供静态查询。回查按调用位置启动。前驱表在请求跳转入边时建立，探测、回查和表达式合并都设有每函数预算。 [回归用例](../../tests/test_native_callsite.py) [调用点实现](../../src/core/native_callsite.cpp)

## Win64 可变参数的栈转交对照

Win64 的第一个栈实参位于调用前的 `[rsp+32]`。`CALL` 压入返回地址后，被调方从入口栈指针的 `+40` 取同一位置，入口 `+8…+39` 是寄存器暂存区。Ghidra 的 Win64 约定按位置对 GPR 和 XMM 分组，调用分析先将候选栈范围换算到被调方视角，再检查别名、栈范围与到达调用的定义。PE 加载器记录 IAT 的 DLL 和符号身份，已知原型可以锁定固定位置。独立的格式串分析器还要求目标已标记为变参、名称匹配受支持的格式函数、最后一个固定参数是字符指针，并能从直接调用取得字符串。它解析后更新该处调用的签名。普通 `va_list` 指针经转交仍只占一个位置，是否读取所指字节取决于被调方的实际路径。 [Win64 约定](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Processors/x86/data/languages/x86-64-win.cspec#L43-L79) [IAT 引用](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Base/src/main/java/ghidra/app/util/opinion/PeLoader.java#L353-L388) [栈候选](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/heritage.cc#L1363-L1426) [调用试验](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/fspec.cc#L5241-L5284) [格式分析与调用点签名](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/DecompilerDependent/src/main/java/ghidra/app/plugin/core/string/variadic/FormatStringAnalyzer.java#L198-L329)

两份公开开发 PE 的 MinGW 包装调用分别在 `+0x120bc` 传入 `%.*g`、在 `+0x4336` 传入 `%.17g`。前者在 R9D 放精度 `17`，在 `[rsp+32]` 放浮点值。后者在 XMM3 与 R9 放同一浮点值。两条链都先将第四位置保存到暂存区，取地址作为 `va_list` 转交给下一层，再由下一层写入 `[rsp+32]`。末端实现从入口 `+40` 取得该指针，按路径推进游标并读取值。DFA 在 `+0x248e4` 和 `+0xc824` 等内层调用前保留 `mem64[rsp+32]=[rbp+56]`，可以按原始 E8 和 `function-asm` 核对。Ghidra 的开发对照恢复了内层五个位置，在 `%.*g` 的外层把精度的位模式解释为极小浮点数，并漏掉栈上的浮点值。若要补足固定栈位置，可以核对调用点的真实栈指针、在各入边都到达的足宽写和目标的对应读取。若要恢复外层变参，还须核对同一次调用实际可达的游标读取。暂存、取地址和传递指针各自仍不足以证明所指值被消费。 [GCC 15.2 Win64 `va_list`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-15.2.0/gcc/config/i386/i386.cc#L4250-L4268) [MinGW 第一层](https://github.com/mingw-w64/mingw-w64/blob/master/mingw-w64-crt/stdio/mingw_snprintf.c#L29-L38) [MinGW 下一层](https://github.com/mingw-w64/mingw-w64/blob/master/mingw-w64-crt/stdio/mingw_vsnprintf.c#L28-L56)
