# 直接调用的整数输入证据

目标入口通过运行时范围或映射中的 ELF、Mach-O 函数记录核实。没有展开记录的匿名 PE 直接调用落点需要位于代码段起点或经过对齐填充，然后在只读窗口中探查。所有路径必须以平衡的栈返回。多字节 NOP 填充需要有已核实的前一函数结束位置。无展开范围的叶体也可跟进有静态目标的平衡尾跳。该窗口只用于当前调用的实参检查。直接调用和恢复堆栈后的跳转可继续查看子目标，较长的短尾跳链共用指令预算和循环检查。寄存器复制和零扩展保留各字节的入口来源。分支各自走到读取、替换或退出，调用后只保留可继续使用的非易失寄存器来源。

每个目标至多扫描 2048 个代码字节、480 条路径指令与 40 个入口状态。一次探测及其子目标共用 1536 条指令、7 个目标和 6 层活动目标的预算。同一次探测可复用无转交环的已闭合子摘要。首次分析调用目标时为当前映像分配 16384 项目标缓存。每项原子保存目标地址以及输入个数、宽度和证据状态，碰撞时可重新计算。调用点定义和呈现选择留在调用方的分析上下文。

隔离试验比较了扩大字节窗口、双候选缓存，以及局部复用分支重访时的解码结果。扩大字节窗口增加了部分查询的路径预算压力。双候选和局部解码复用在整批查询中的收益随样本变化，当前每个缓存索引保留一个摘要，分支仍按访问到的指令解码。

扩大单项缓存的容量减少了公开大映像的目标重算。相对原 8192 项，每个实际分析调用的映像增加 64 KiB，打开和关闭映像仍使用会话原有的资源生命周期。首轮系统缓存影响墙钟，使用正反查询顺序复核输出与延迟。

Win64 和 SysV 分别使用各自的整数寄存器顺序。遇到先读后写的浮点寄存器、入口栈参数、无法跟进的目标或预算边界时，仍可显示已经实际读取的寄存器。Win64 在已见窄 RAX 的正常返回、所有未核实边无原始 XMM 存活、整数前缀连续且余整数槽无未决时，可交给调用方进一步检查出站寄存器和栈位置。另一条路径的未知控制流或明确 ABI 冲突仍会阻止闭合。经子调用看到的有界前缀保留其开放状态。未决槽、宽度不一致、额外的出栈输入和未能验证的参数准备由调用方继续核对。只有物理布局闭合时才显示完整参数列表。高字节单独读取需要已核实的宽度和调用者定义。结果存储检查追踪经入口指针写入的内存与返回寄存器的指针来源。已核实的子目标可通过调用或尾跳交回这两种关系。寄存器保存和固定的局部栈槽保留可追踪的指针来源。经已知子调用观察到的写入需要和真实返回关系相符，才会阻止提升一个返回类型不明的目标。

链接名作为独立证据。多个名称映射到同一地址时保留歧义，项目标签仅影响显示。MSVC 的实例与静态函数编码分别核对，返回聚合、变参和浮点输入保留现有表示。Itanium 替代编号从作用域前缀和内部类型到外层复合类型依次分配。嵌套名同时核对含对象指针和不含对象指针的两种布局。若实际连续读取与一种布局相符，调用方还会检查额外的寄存器和出栈参数准备。未完整扫描的正文和仍可采用的另一种输入数分别标记。若额外槽的入口值在所有可达的返回、尾边和未核实边之前都被完整替换，且没有未决别名，较短的物理布局可以继续使用。能够结束物理备选的覆盖证据不包含源码中未使用的形参信息。未读的编码槽位和读宽与编码不同的槽位需要逐路径定义。读取 32 位整数的低 16 位属于目标内的消费，给调用点呈现原 32 位整数仍需该宽度的调用者定义。类型编码解析与显示共用有界解析器。具名参数证据先区分已核实的 ABI 布局、明确冲突和无法识别的语法。普通或模板名称缺少可用布局时，仍从入口的实际读写恢复物理证据。Itanium 最后一个组件的模板实例影响是否编码返回类型。模板类型形参作为独立的替代项，替代表按遇到顺序记载作用域、模板前缀和参数组件。参数包仅在实际元素及扩展形式已知时展开。留有歧义的替代序列继续使用机器读取证据。COFF 对长链接名保留完整的有界字符串视图。多个或无法完整读取的绑定不能提供唯一原型。 [Itanium C++ ABI 的替代编码](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangling-compression) · [Itanium 模板参数和函数类型](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangle.template-param) · [LLVM 的 MSVC 参数列表解析](https://llvm.org/doxygen/MicrosoftDemangle_8cpp_source.html)

Itanium 的完整对象和基类构造或析构可能共享入口。检查名字的最后一个组件是否为真正的 C1/C2 或 D1/D2，确认剩余编码、映射地址及其他符号来源一致。共享入口需实际消费完整的 64 位对象指针及其余连续物理输入位置。普通形参的编码宽度与实际读取不同时，调用方逐路径核实需要的字节。隐藏 VTT 的额外读取、删除析构、无法完整读取的拼写和其他别名保留原有物理表现。同址布局不作为标量返回类型的依据。 [Itanium 的生命周期变体](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#mangle.ctor-dtor) · [虚表表与构造函数参数](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#vtt)

Ghidra 先核对参数候选的定义祖先与栈别名，再按 ABI 位置筛选并生成输入。DFA 使用有界入口解码和调用者定义，保留二进制查询的地址证据。两者可以对同一机器码得到不同的类型宽度。 [Ghidra 的候选输入判定](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/fspec.cc#L5220-L5357) · [祖先定义分析](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Features/Decompiler/src/decompile/cpp/funcdata_varnode.cc#L1983-L2151) · [Win64 的整数与浮点组](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Processors/x86/data/languages/x86-64-win.cspec#L58-L105)

经只读普通导入槽或已核实的单跳 thunk 调用 Win64 CRT 时，可按公开固定原型追踪交给字符串、缓冲区和分配函数的入口值。模块身份与原始导入名同时核对。延迟导入、可写槽、未知模块、寄存器间接目标和可变参数调用保留原有观察。固定原型只提供输入位置及宽度。 [Microsoft CRT 原型](https://learn.microsoft.com/en-us/cpp/standard-library/cstring) · [缓冲区函数](https://learn.microsoft.com/en-us/cpp/c-runtime-library/buffer-manipulation) · [UCRT 部署和 APISet](https://learn.microsoft.com/en-us/cpp/windows/universal-crt-deployment)

返回类型未知时，经入口指针写入并返回同一地址会使输入布局保持开放。当前直接调用仍可用 `[in …]` 呈现已经读取且在调用点有证据的物理位置，保留间隔中的未知位置。递归探测只沿用该目标的存储与返回别名事实。相同的机器行为也可来自显式指针或引用返回。MSVC x64 非静态成员的对象指针先于隐藏返回指针，全局和静态成员的隐藏返回指针占首个位置。 [Microsoft x64 返回规则](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention#return-values) · [Ghidra 的 Win64 实例方法模型](https://github.com/NationalSecurityAgency/ghidra/blob/dcce2022b68c68201787615fc0bb5942d5f0b5ea/Ghidra/Processors/x86/data/languages/x86-64-win.cspec#L133-L148) · [Itanium 的间接返回与引用返回](https://itanium-cxx-abi.github.io/cxx-abi/abi.html#return-values)

Win64 入口寄存器复制到自己的 home 槽时，探测记录存入的入口字节。实际读取、返回或核实的转交可用这些来源。对齐重装延续原寄存器的字节来源，覆盖仅清除相交字节。栈位置以函数进入时的 RSP 为基准，局部用到该地址后仍可核实实际读取。栈指针外逃或未经核实的调用可能改写 home 时，相应来源转为未决。只有完整核实的子过程能证明写入局限在它自己的帧中。经 home 重装到 RAX 的原指针仍参与隐藏返回检查。 [Microsoft x64 参数与可变参数](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention#parameter-passing) · [x64 栈使用规则](https://learn.microsoft.com/en-us/cpp/build/stack-usage#stack-allocation)

变参序言可以保存后续可能使用的寄存器，一条实际路径也可能从未消费那些值。只看到暂存、`va_list` 地址外逃或更深层尚未解开的转交时，调用保留原地址和可核实的物理输入快照。原本按序呈现的回调、上下文或格式化值可能回到这种表示，调用点的实值仍可在原指令行或其准备指令中查看。合成 PE 验证了同槽重装、整槽和局部覆盖、外逃写入以及普通指针返回。独立编译的 Win64 与 SysV 对照覆盖真实变参和定长转交。
