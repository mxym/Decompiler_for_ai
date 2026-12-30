#include "native_call_inputs.hpp"
#include "native_abi_inputs.hpp"
#include "native_abi_body.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"
#include "native_image.hpp"
#include "native_liveness.hpp"
#include "native_micro_ir.hpp"
#include "native_noreturn.hpp"
#include "native_pe_runtime.hpp"
#include "native_switch.hpp"
#include "native_stack_amount.hpp"
#include "native_stack_reads.hpp"
#include "native_stack_scalars.hpp"
#include "native_stack_mask.hpp"
#include "native_winapi.hpp"
#include "native_value_bits.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_indirect.hpp"
#include "demangle.hpp"
#include <bit>
#include <bitset>
#include <charconv>
#include <cstring>
#include <initializer_list>
#include <mutex>
#include <utility>

namespace dfa::native {
const AbiDescriptor &abi_at(const Image &image,std::uint32_t entry) {
    if (image.go_code(entry)) return unknown_abi;
    if (image.is_elf() || image.is_macho()) return sysv64_abi;
    if (!image.pe.pe64 || image.pe.machine!=0x8664 || !windows_user_subsystem(image.pe.subsystem) ||
        image.vectorcall_entry(entry)) return unknown_abi;
    return win64_abi;
}

namespace {
using U32=std::uint32_t;
constexpr int stack_span=8*static_cast<int>(WinStackWidths{}.size());
static_assert(stack_span==sizeof(StackMask)*8);
using Reg=ZydisRegister;
using Operand=ZydisDecodedOperand;
using View=std::string_view;
using Ins=ZydisDecodedInstruction;

enum class CallEnd : std::uint8_t { Returns, Unwinds, Resumes, Exits };
CallInputs gnu_inputs(View name,CallEnd &end);

CallInputs runtime_inputs(View linkage,CallEnd &end,bool &byte_character) {
    const auto split=linkage.find('!');
    if (split==linkage.npos) return {};
    const auto module=linkage.substr(0,split);
    const auto same_module=[module](View expected) {return pe_module_is(module,expected);};
    const auto runtime=pe_runtime(module);
    const auto symbol=linkage.substr(split+1);
    const auto fixed=[](std::initializer_list<unsigned> widths,unsigned vectors=0) {
        CallInputs result;
        if (widths.size()>4+result.stack.size()) return result;
        result.count=std::min(4u,static_cast<unsigned>(widths.size()));
        std::copy_n(widths.begin(),result.count,result.bits.begin());
        for (unsigned i=4;i<widths.size();++i)
            result.stack[i-4]=static_cast<std::uint8_t>(widths.begin()[i]);
        result.vectors=static_cast<std::uint8_t>(vectors);
        result.resolved=result.encoded=true;
        return result;
    };
    if (pe_cxx_abi(runtime)) {
        if (pe_cxx_terminates(runtime,symbol)) {
            end=CallEnd::Exits;
            return symbol=="__cxa_call_terminate" ? fixed({64}) : fixed({});
        }
        if (runtime==PeRuntime::Libstdcpp || symbol.starts_with("__cxa_"))
            return gnu_inputs(symbol,end);
        return {};
    }
    if (symbol=="__stack_chk_fail" && same_module("libssp-0.dll")) {
        end=CallEnd::Exits;
        return fixed({});
    }
    if (pe_unwinder(runtime)) {
        if (runtime==PeRuntime::Libgcc && symbol=="__emutls_get_address") return fixed({64});
        if (symbol!="_Unwind_Resume") return {};
        end=CallEnd::Resumes;
        return fixed({64});
    }
    if (pe_cxx_throw(linkage)) {
        end=CallEnd::Unwinds;
        return fixed({64,64});
    }
    if ((symbol=="longjmp" || symbol=="_longjmp") &&
        (same_module("msvcrt.dll") || same_module("ucrtbase.dll") || same_module("ucrtbased.dll") ||
         same_module("api-ms-win-crt-private-l1-1-0.dll") ||
         same_module("api-ms-win-crt-runtime-l1-1-0.dll") || pe_vcruntime(module))) {
        end=CallEnd::Unwinds;
        return fixed({64,32});
    }
    if ((symbol=="__intrinsic_setjmp" || symbol=="__intrinsic_setjmpex") &&
        (pe_vcruntime(module) || same_module("api-ms-win-crt-private-l1-1-0.dll"))) return fixed({64,64});
    if (same_module("libwinpthread-1.dll")) {
        if (symbol=="pthread_self") return fixed({});
        if (symbol=="clock_gettime32" || symbol=="clock_gettime64" ||
            symbol=="clock_getres32" || symbol=="clock_getres64") return fixed({32,64});
    }
    // These imports often sit just behind a local wrapper. DWORD
    // flags are narrower than pointers and SIZE_T on Win64.
    if (same_module("kernel32.dll") || same_module("kernelbase.dll")) {
        if (symbol=="RaiseException") return fixed({32,32,32,64});
        if (symbol=="GetCurrentProcess" || symbol=="GetCurrentThread" ||
            symbol=="GetCurrentThreadId" || symbol=="GetCurrentProcessId" ||
            symbol=="GetCurrentProcessorNumber" || symbol=="GetLastError" ||
            symbol=="GetTickCount" || symbol=="GetTickCount64" || symbol=="TlsAlloc")
            return fixed({});
        if (symbol=="QueryPerformanceCounter" || symbol=="QueryPerformanceFrequency" ||
            symbol=="GetSystemTimeAsFileTime" || symbol=="GetSystemTimePreciseAsFileTime" ||
            symbol=="GetSystemInfo" || symbol=="GetNativeSystemInfo" ||
            symbol=="GetSystemTime" || symbol=="GetLocalTime" || symbol=="GetTimeZoneInformation" ||
            symbol=="GetDynamicTimeZoneInformation" || symbol=="GetModuleHandleA" || symbol=="GetModuleHandleW" ||
            symbol=="GetCurrentProcessorNumberEx") return fixed({64});
        if (symbol=="FreeLibrary" || symbol=="CloseHandle" || symbol=="FindClose" ||
            symbol=="SetEvent" || symbol=="ResetEvent" || symbol=="ReleaseMutex" ||
            symbol=="GetThreadId" || symbol=="GetProcessId" || symbol=="GetFileType" ||
            symbol=="LoadLibraryA" || symbol=="LoadLibraryW") return fixed({64});
        if (symbol=="TlsGetValue" || symbol=="TlsFree") return fixed({32});
        if (symbol=="TlsSetValue") return fixed({32,64});
        if (symbol=="GetProcAddress") return fixed({64,64});
        if (symbol=="LoadLibraryExA" || symbol=="LoadLibraryExW") return fixed({64,64,32});
        if (symbol=="GetThreadTimes" || symbol=="GetProcessTimes") return fixed({64,64,64,64,64});
        if (symbol=="InitializeCriticalSectionAndSpinCount") return fixed({64,32});
        if (symbol=="InitializeCriticalSectionEx") return fixed({64,32,32});
        if (symbol=="WideCharToMultiByte") return fixed({32,32,64,32,64,32,64,64});
        if (symbol=="MultiByteToWideChar") return fixed({32,32,64,32,64,32});
        if (symbol=="EnterCriticalSection" || symbol=="LeaveCriticalSection" ||
            symbol=="TryEnterCriticalSection" || symbol=="InitializeCriticalSection" ||
            symbol=="DeleteCriticalSection" || symbol=="InitializeSRWLock" ||
            symbol=="AcquireSRWLockExclusive" || symbol=="AcquireSRWLockShared" ||
            symbol=="TryAcquireSRWLockExclusive" || symbol=="TryAcquireSRWLockShared" ||
            symbol=="ReleaseSRWLockExclusive" || symbol=="ReleaseSRWLockShared") return fixed({64});
        if (symbol=="VirtualAlloc") return fixed({64,64,32,32});
        if (symbol=="VirtualFree") return fixed({64,64,32});
        if (symbol=="VirtualProtect") return fixed({64,64,32,64});
        if (symbol=="VirtualQuery") return fixed({64,64,64});
        return {};
    }
    if (same_module("user32.dll")) {
        if (symbol=="ClipCursor" || symbol=="GetClipCursor" || symbol=="GetCursorPos" ||
            symbol=="GetKeyboardState") return fixed({64});
        if (symbol=="GetKeyState" || symbol=="GetAsyncKeyState") return fixed({32});
        if (symbol=="MapVirtualKeyW" || symbol=="MapVirtualKeyA") return fixed({32,32});
        if (symbol=="ToUnicode") return fixed({32,32,64,64,32,32});
        if (symbol=="EnumDisplayMonitors") return fixed({64,64,64,64});
        return {};
    }
    const bool crt=same_module("msvcrt.dll") || same_module("ucrtbase.dll") || same_module("ucrtbased.dll");
    if (symbol=="_errno" && (crt || same_module("api-ms-win-crt-runtime-l1-1-0.dll")))
        return fixed({});
    if ((symbol=="getenv" || symbol=="_wgetenv") &&
        (crt || same_module("api-ms-win-crt-environment-l1-1-0.dll"))) return fixed({64});
    if ((symbol=="_time32" || symbol=="_time64") &&
        (crt || same_module("api-ms-win-crt-time-l1-1-0.dll"))) return fixed({64});
    if (symbol=="__acrt_iob_func" && (same_module("ucrtbase.dll") || same_module("ucrtbased.dll") ||
        same_module("api-ms-win-crt-stdio-l1-1-0.dll"))) return fixed({32});
    if ((symbol=="_assert" || symbol=="_wassert") && (crt || same_module("api-ms-win-crt-runtime-l1-1-0.dll"))) {
        // Windows can offer an Ignore option. Only the inputs are known.
        return fixed({64,64,32});
    }
    if ((crt || same_module("api-ms-win-crt-runtime-l1-1-0.dll")) &&
        (symbol=="abort" || symbol=="exit" || symbol=="_exit" || symbol=="_Exit" || symbol=="quick_exit")) {
        end=CallEnd::Exits;
        return symbol=="abort" ? fixed({}) : fixed({32});
    }
    // Fixed Win64 CRT inputs. All are pointers or size_t except for the
    // second position of a few string and memory operations.
    struct Contract {View name; unsigned count,second=64; bool byte_character=false;};
    static constexpr Contract stream[]={
        {"fclose",1},{"fflush",1},{"feof",1},{"ferror",1},{"fread",4},{"fwrite",4},
        {"fopen",2},{"_wfopen",2},{"fputs",2},{"fputws",2},{"fgetc",1},{"fgetwc",1},
        {"ftell",1},{"_ftelli64",1},
    };
    static constexpr Contract contracts[]={
        {"malloc",1},{"calloc",2},{"realloc",2},{"free",1},
        {"memcpy",3},{"memmove",3},{"memcmp",3},{"memchr",3,32,true},{"memset",3,32,true},
        {"wmemcpy",3},{"wmemmove",3},{"wmemcmp",3},{"wmemchr",3,16},{"wmemset",3,16},
        {"strlen",1},{"wcslen",1},{"strnlen",2},{"wcsnlen",2},
        {"strcpy",2},{"wcscpy",2},{"strncpy",3},{"wcsncpy",3},
        {"strcat",2},{"wcscat",2},{"strncat",3},{"wcsncat",3},
        {"strcmp",2},{"wcscmp",2},{"strncmp",3},{"wcsncmp",3},
        {"strstr",2},{"wcsstr",2},{"strchr",2,32},{"strrchr",2,32},{"wcschr",2,16},{"wcsrchr",2,16},
    };
    const Contract *match=nullptr;
    const auto lookup=[&](std::span<const Contract> group) {
        for (const auto &contract:group) if (contract.name==symbol) { match=&contract; break; }
    };
    if (crt || same_module("api-ms-win-crt-heap-l1-1-0.dll") ||
        same_module("api-ms-win-crt-string-l1-1-0.dll") || same_module("api-ms-win-crt-private-l1-1-0.dll"))
        lookup(contracts);
    if (!match && (crt || same_module("api-ms-win-crt-stdio-l1-1-0.dll"))) lookup(stream);
    if (!match && (crt || same_module("api-ms-win-crt-math-l1-1-0.dll"))) {
        // Fixed, scalar-only C math signatures. A local wrapper can
        // pass the value straight through or change its precision.
        const auto name=symbol.ends_with('f') && symbol!="erf" ? symbol.substr(0,symbol.size()-1) : symbol;
        const unsigned bits=name.size()==symbol.size() ? 64u : 32u;
        static constexpr View unary[]={
            "acos","acosh","asin","asinh","atan","atanh","cbrt","ceil","cos","cosh","erf","erfc",
            "exp","exp2","expm1","fabs","floor","ilogb","lgamma","log","log10","log1p","log2","logb",
            "nearbyint","rint","round","sin","sinh","sqrt","tan","tanh","tgamma","trunc",
        };
        static constexpr View binary[]={
            "atan2","copysign","fdim","fmax","fmin","fmod","hypot","nextafter","pow","remainder",
        };
        if (std::ranges::find(unary,name)!=std::end(unary)) return fixed({bits},1);
        if (std::ranges::find(binary,name)!=std::end(binary)) return fixed({bits,bits},3);
        if (name=="fma") return fixed({bits,bits,bits},7);
        if (name=="ldexp" || name=="scalbn") return fixed({bits,32},1);
    }
    if (!match) return {};
    CallInputs result;
    byte_character=match->byte_character;
    result.count=match->count;
    std::fill_n(result.bits.begin(),result.count,64u);
    if (match->count>=2) result.bits[1]=match->second;
    result.resolved=result.encoded=true;
    return result;
}

struct LinkageName {
    View primary{};
    View alternate{};

    bool contains(View name) const { return primary==name || alternate==name; }
};

std::optional<LinkageName> lifetime_pair(View a,View b,bool macho) {
    const auto complete=complete_lifetime_alias(a,b,macho);
    if (complete.empty()) return {};
    return LinkageName{complete,complete==a ? b : a};
}

std::optional<LinkageName> symbol_linkage(const Image &image,NativeSymbols &table,U32 target) {
    const auto &symbols=table.load(image);
    if (const auto name=symbols.evidence_name(target)) return LinkageName{*name};
    const auto [a,b]=symbols.alias_pair(target);
    return lifetime_pair(a,b,image.is_macho());
}

std::optional<LinkageName> linkage_name(const Image &image,U32 target) {
    if (image.symbols) return symbol_linkage(image,*image.symbols,target);
    const auto coff=image.coff ? symbol_linkage(image,*image.coff,target) :
        std::optional<LinkageName>(LinkageName{});
    if (!coff) return {};
    const auto exports=image.export_aliases(target);
    if (exports.empty()) return coff;
    if (exports.size()>2) return {};
    std::array<View,2> names{};
    for (std::size_t i=0;i<exports.size();++i) {
        const auto bytes=image.at(exports[i].second);
        if (bytes.empty()) return {};
        const auto *start=reinterpret_cast<const char *>(bytes.data());
        const auto *end=static_cast<const char *>(std::memchr(start,0,std::min(bytes.size(),std::size_t{4096})));
        if (!end || end==start) return {};
        names[i]=View(start,end);
        if (image.export_rva(names[i])!=target) return {};
    }
    const auto exported=exports.size()==2 ? lifetime_pair(names[0],names[1],false) :
        std::optional<LinkageName>(LinkageName{names[0]});
    if (!exported || coff->primary.empty()) return exported;
    if (coff->alternate.empty()) return exported->contains(coff->primary) ? exported : std::nullopt;
    if (!coff->contains(exported->primary) ||
        (!exported->alternate.empty() && !coff->contains(exported->alternate))) return {};
    return coff;
}

unsigned itanium_width(View type,bool sysv) {
    if (type.starts_with('P') || type.starts_with('R') || type.starts_with('O') || type=="Dn") return 64;
    if (type.size()!=1) return 0;
    switch (type[0]) {
    case 'b':case 'a':case 'c':case 'h':return 8;
    case 's':case 't':return 16;
    case 'i':case 'j':return 32;
    case 'w':return sysv ? 32u : 16u;
    case 'l':case 'm':return sysv ? 64u : 32u;
    case 'x':case 'y':return 64;
    default:return 0;
    }
}

std::optional<unsigned> template_parameter(View type);

struct ItaniumSubstitutions {
    // A key identifies the type after expanding earlier substitutions.
    // Substitution numbering follows inner types and scope prefixes first.
    static constexpr std::size_t key_limit=512;
    struct Type {
        std::string key;
        unsigned width=0;
        bool record=false;
        View argument;
    };
    std::array<Type,48> entries;
    std::array<View,32> arguments{};
    std::size_t count=0;

    bool add(const Type &type) {
        for (std::size_t i=0;i<count;++i) if (entries[i].key==type.key) return true;
        if (count==entries.size()) return false;
        entries[count++]=type;
        return true;
    }

    static View component(View &tail) {
        unsigned length=0;
        const auto end=tail.data()+tail.size();
        const auto number=std::from_chars(tail.data(),end,length);
        if (number.ec!=std::errc{} || !length || length>static_cast<std::size_t>(end-number.ptr)) return {};
        const auto piece=tail.substr(0,number.ptr-tail.data()+length);
        tail.remove_prefix(piece.size());
        return piece;
    }

    bool substitution(View &tail,Type &type) const {
        const auto stop=tail.find('_');
        if (stop==tail.npos || stop>3) return false;
        unsigned index=0;
        if (stop>1) {
            const auto encoded=tail.substr(1,stop-1);
            if (encoded.size()>1 && encoded.front()=='0') return false;
            if (encoded.find_first_not_of("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ")!=encoded.npos) return false;
            const auto seq=std::from_chars(encoded.data(),encoded.data()+encoded.size(),index,36);
            if (seq.ec!=std::errc{} || seq.ptr!=encoded.data()+encoded.size()) return false;
            ++index;
        }
        if (index>=count) return false;
        type=entries[index];
        tail.remove_prefix(stop+1);
        return true;
    }

    bool template_list(View &tail,Type &type,bool sysv,unsigned level) {
        if (level>=16 || tail.empty()) return false;
        const char *positions[33];
        std::size_t size=0;
        if (!itanium::TemplateArgumentTypes(tail.data(),positions,std::size(positions),size) ||
            positions[size]>=tail.data()+tail.size() || *positions[size]!='E') return false;
        type.key+=tail.front();
        for (std::size_t i=0;i<size;++i) {
            const View argument(positions[i],positions[i+1]);
            auto part=argument;
            Type parsed;
            if (part.starts_with('J')) {
                if (!template_list(part,parsed,sysv,level+1)) return false;
            } else if (part.size()>=4 && part.starts_with('L') && part.ends_with('E') &&
                       View("bcahstijlmxy").find(part[1])!=View::npos &&
                       part.substr(2,part.size()-3).find_first_not_of("n0123456789")==part.npos) {
                parsed.key=part;
                part={};
            } else if (!read(part,parsed,sysv,level+1)) return false;
            if (!part.empty() || type.key.size()+parsed.key.size()+1>key_limit) return false;
            type.key+=parsed.key;
        }
        type.key+='E';
        tail.remove_prefix(positions[size]+1-tail.data());
        return true;
    }

    bool read(View &tail,Type &type,bool sysv,unsigned level=0) {
        if (level>=16 || tail.empty()) return false;
        const auto c=tail.front();
        if (c=='T') {
            const auto end=tail.find('_');
            if (end==tail.npos) return false;
            const auto token=tail.substr(0,end+1);
            const auto param=template_parameter(token);
            if (!param || *param>=arguments.size() || arguments[*param].empty()) return false;
            type={std::string(token),0,false,arguments[*param]};
            tail.remove_prefix(token.size());
            return add(type);
        }
        if (c=='S') {
            if (tail.size()>=2 && View("absiod").find(tail[1])!=View::npos) {
                type={"t"+std::string(tail.substr(0,2)),0,true};
                tail.remove_prefix(2);
            } else if (!substitution(tail,type)) return false;
            if (!tail.starts_with('I')) return true;
            return type.record && template_list(tail,type,sysv,level+1) && add(type);
        }
        if (View("PROKVr").find(c)!=View::npos) {
            const bool pointer=c=='P' || c=='R' || c=='O';
            const auto size=pointer ? 1u : tail.find_first_not_of("KVr");
            if (size==tail.npos) return false;
            const auto prefix=tail.substr(0,size);
            tail.remove_prefix(size);
            if (!pointer && tail.starts_with('F')) return false;
            if (!read(tail,type,sysv,level+1)) return false;
            if (prefix.size()+type.key.size()>key_limit) return false;
            type.key.insert(0,prefix);
            if (pointer) {
                type.width=64;
                type.record=false;
            }
            return add(type);
        }
        if (c=='N' || (c>='1' && c<='9')) {
            const bool nested=c=='N';
            if (nested) tail.remove_prefix(1);
            type={"t",0,true};
            do {
                if (tail.starts_with('S')) {
                    if (type.key!="t" || !substitution(tail,type) || !type.key.starts_with('t')) return false;
                } else {
                    const auto part=component(tail);
                    if (part.empty() || type.key.size()+part.size()>key_limit) return false;
                    type.key.append(part);
                    if (!add(type)) return false;
                }
                if (tail.starts_with('I') && (!template_list(tail,type,sysv,level+1) || !add(type))) return false;
            } while (nested && !tail.empty() && !tail.starts_with('E'));
            if (nested) {
                if (!tail.starts_with('E')) return false;
                tail.remove_prefix(1);
            }
            return true;
        }
        if (c=='F') {
            tail.remove_prefix(1);
            type.key="F";
            if (tail.starts_with('Y')) {
                type.key+='Y';
                tail.remove_prefix(1);
            }
            for (unsigned i=0;i<16;++i) {
                if (tail.starts_with('E')) {
                    if (!i) return false;
                    tail.remove_prefix(1);
                    type.key+='E';
                    return add(type);
                }
                Type part;
                if (!read(tail,part,sysv,level+1)) return false;
                if (type.key.size()+part.key.size()>=key_limit) return false;
                type.key+=part.key;
            }
            return false;
        }
        const auto atom=tail.substr(0,c=='D' ? 2 : 1);
        unsigned width=itanium_width(atom,sysv);
        if (!width && (atom.size()==1 ? View("vdefgnoz").find(c)==View::npos :
                                       (atom!="Ds" && atom!="Di" && atom!="Du"))) return false;
        if (atom=="Ds") width=16;
        if (atom=="Di") width=32;
        if (atom=="Du") width=8;
        type={std::string(atom),width,false,atom};
        tail.remove_prefix(atom.size());
        return true;
    }
};

enum class ItaniumType { Unknown, Integer, Record, Floating, Variadic, Void };

struct ItaniumSlot {
    ItaniumType type=ItaniumType::Unknown;
    unsigned bits=0;
};

ItaniumSlot itanium_slot(View type,bool sysv) {
    const auto cv=type.find_first_not_of("KVr");
    if (cv==type.npos) return {};
    type.remove_prefix(cv);
    if (const auto width=itanium_width(type,sysv)) return {ItaniumType::Integer,width};
    if (type=="Ds") return {ItaniumType::Integer,16};
    if (type=="Di") return {ItaniumType::Integer,32};
    if (type=="Du") return {ItaniumType::Integer,8};
    if (type=="z") return {ItaniumType::Variadic};
    if (type=="v") return {ItaniumType::Void};
    if (type=="f" || type=="d") return {ItaniumType::Floating,type=="f" ? 32u : 64u};
    if (type=="e" || type=="g" || type.starts_with("Dv") ||
        type.starts_with("DF") || type.starts_with('C') || type.starts_with('G'))
        return {ItaniumType::Floating};
    if (type.starts_with('N') || type.starts_with("St") || type.starts_with("Sa") ||
        type=="Sb" || type=="Ss" || type=="Si" || type=="So" || type=="Sd" ||
        (type.front()>='1' && type.front()<='9')) return {ItaniumType::Record};
    return {};
}

std::optional<unsigned> template_parameter(View type) {
    if (type=="T_") return 0;
    if (type.size()<3 || !type.starts_with('T') || !type.ends_with('_')) return {};
    unsigned index=0;
    const auto end=type.data()+type.size()-1;
    const auto parsed=std::from_chars(type.data()+1,end,index);
    if (parsed.ec!=std::errc{} || parsed.ptr!=end || index==UINT32_MAX) return {};
    return index+1;
}

// Use the demangler to locate the outer components and template lists. A
// template of an enclosing class does not encode the function's return type.
using RecordKeys=std::array<std::string,4>;
struct MemberKey {
    View owner,arguments;
    bool operator==(const MemberKey &) const = default;
};
InputEncoding itanium_inputs(View raw,bool sysv,unsigned capacity,RecordKeys *records=nullptr,
                             MemberKey *member=nullptr) {
    if (raw.size()>1024 || raw.find_first_of(".@$")!=raw.npos) return {};
    char name[1025];
    std::copy(raw.begin(),raw.end(),name);
    name[raw.size()]='\0';
    const char *positions[65];
    const auto count=itanium::FunctionTypes(name,positions,std::size(positions));
    if (!count) return {};
    for (std::size_t i=0;i<count;++i)
        if (View(positions[i],positions[i+1])=="z") return {{},true};

    View path(name+2,positions[0]);
    const bool nested=path.starts_with('N');
    if (path.starts_with('Z')) return {}; // Local names can use an internal convention.
    bool object=false;
    if (nested) {
        if (!path.ends_with('E')) return {};
        path.remove_prefix(1);
        path.remove_suffix(1);
        const auto first=path.find_first_not_of("KVrRO");
        if (first==path.npos) return {};
        object=first!=0;
        path.remove_prefix(first);
    } else if (path.starts_with("St")) path.remove_prefix(2);

    // Record substitutions as each component completes. A template prefix
    // precedes its argument types and the enclosing instantiated scope.
    // Keep using independently classified types if the table loses its order.
    bool simple=true;
    bool ordered=true;
    bool wants_substitutions=false;
    for (std::size_t i=0;i<count;++i) wants_substitutions|=*positions[i]=='S';
    std::optional<ItaniumSubstitutions> substitutions;
    if (wants_substitutions || records) substitutions.emplace();
    std::string prefix="t";
    View component;
    const char *template_args=nullptr;
    unsigned parts=0;
    while (!path.empty()) {
        const auto start=path.data();
        auto explicit_path=path;
        const auto explicit_component=ItaniumSubstitutions::component(explicit_path);
        const auto *end=itanium::NameComponent(start);
        if (!end || end<=start || end>start+path.size() || ++parts>24) return {};
        component=View(start,end);
        simple&=explicit_component==component;
        path.remove_prefix(component.size());
        if (substitutions && ordered && !path.empty()) {
            prefix.append(component);
            ordered=explicit_component==component && substitutions->add({prefix,0,true});
        }
        template_args=nullptr;
        if (path.starts_with('I')) {
            simple=false;
            template_args=path.data();
            const auto *end=itanium::TemplateArguments(template_args);
            if (!end || end>path.data()+path.size()) return {};
            if (substitutions && ordered) {
                auto pending=View(template_args,end);
                ItaniumSubstitutions::Type scope{prefix,0,true};
                ordered=substitutions->template_list(pending,scope,sysv,0) && pending.empty();
                if (ordered && end!=path.data()+path.size()) {
                    ordered=substitutions->add(scope);
                    prefix=scope.key;
                }
            }
            path.remove_prefix(end-path.data());
        }
    }
    const bool lifetime=component=="C1" || component=="D1";
    const bool other_lifetime=component.starts_with('C') || component.starts_with('D');
    if ((nested ? parts<2 : parts!=1) || (other_lifetime && !lifetime)) return {};
    if (component=="D1" && (count!=1 || View(positions[0],positions[1])!="v")) return {{},true};
    const bool conversion=component.starts_with("cv");
    object|=lifetime || conversion;
    const bool template_result=template_args && !lifetime && !conversion;
    if (template_result && count<2) return {};

    const char *arguments[33];
    std::size_t arguments_count=0;
    if (template_args && !itanium::TemplateArgumentTypes(template_args,arguments,std::size(arguments),arguments_count))
        return {};
    if (substitutions) for (std::size_t i=0;i<arguments_count;++i)
        substitutions->arguments[i]=View(arguments[i],arguments[i+1]);
    EncodedInputs layout;
    layout.optional_object=nested && !object;
    layout.qualified_member=object && nested && simple && !lifetime && !conversion && !template_result;
    if (member && layout.qualified_member) {
        const auto before=component.data()-name;
        *member={raw.substr(0,before),raw.substr(before+component.size())};
    }
    const auto resolve=[&](View type) {
        if (ordered && substitutions) {
            auto pending=type;
            ItaniumSubstitutions::Type resolved;
            if (substitutions->read(pending,resolved,sysv) && pending.empty()) {
                if (resolved.width) return ItaniumSlot{ItaniumType::Integer,resolved.width};
                if (resolved.record) {
                    // Keys are local to a comparison. A substitution
                    // token alone (such as S0_) changes meaning with
                    // the function's enclosing scope. Require a full
                    // expansion into simple length-prefixed names.
                    if (records && simple && !layout.optional_object && !lifetime &&
                        !conversion && !template_result && layout.count<records->size() &&
                        resolved.key.starts_with('t') && resolved.key.size()>1) {
                        auto tail=View(resolved.key).substr(1);
                        while (!tail.empty() && !ItaniumSubstitutions::component(tail).empty()) {}
                        if (tail.empty()) (*records)[layout.count]=resolved.key;
                    }
                    return ItaniumSlot{ItaniumType::Record};
                }
                if (!resolved.argument.empty()) return itanium_slot(resolved.argument,sysv);
            } else ordered=false;
        }
        if (const auto index=template_parameter(type);index && *index<arguments_count)
            return itanium_slot(View(arguments[*index],arguments[*index+1]),sysv);
        return itanium_slot(type,sysv);
    };

    layout.unknown_return=!lifetime;
    bool missing=false, incompatible=false;
    if (template_result) {
        const View result(positions[0],positions[1]);
        const auto slot=resolve(result);
        layout.unknown_return=slot.type!=ItaniumType::Integer && slot.type!=ItaniumType::Void &&
            !(slot.type==ItaniumType::Floating && slot.bits);
        missing=layout.unknown_return;
    }
    if (object) layout.bits[layout.count++]=64;
    const auto first=std::size_t(template_result);
    if (count==first+1 && View(positions[first],positions[count])=="v")
        return missing ? InputEncoding{} : InputEncoding{layout};

    // An unexpanded template argument pack does not count as one slot.
    // Resolve an outer expansion only when the actual argument pack and the
    // repeated type are both known. Other forms still have machine evidence.
    const auto append=[&](ItaniumSlot slot) {
        if (slot.type==ItaniumType::Variadic) incompatible=true;
        if (layout.count>=capacity) {
            incompatible=true;
            return;
        }
        if (slot.type==ItaniumType::Floating) {
            if (sysv || !slot.bits) incompatible=true;
            else layout.floating|=1u<<layout.count;
        } else if (slot.type!=ItaniumType::Integer && (slot.type!=ItaniumType::Record || sysv)) missing=true;
        layout.bits[layout.count++]=slot.bits;
    };
    for (auto i=first;i<count;++i) {
        const View type(positions[i],positions[i+1]);
        if (!type.starts_with("Dp")) {
            const auto slot=resolve(type);
            if (type.starts_with('S') && simple && substitutions && slot.type==ItaniumType::Unknown)
                return {{},true}; // A simple, fully ordered substitution could not bind.
            append(slot);
            continue;
        }
        ordered=false;
        auto repeated=type.substr(2);
        const bool reference=repeated.starts_with('P') || repeated.starts_with('R') || repeated.starts_with('O');
        if (reference) repeated.remove_prefix(1);
        const auto index=template_parameter(repeated);
        if (!index || *index>=arguments_count || *arguments[*index]!='J') {
            missing=true;
            continue;
        }
        const char *pack[17];
        std::size_t size=0;
        if (!itanium::TemplateArgumentTypes(arguments[*index],pack,std::size(pack),size) ||
            pack[size]+1!=arguments[*index+1]) {
            missing=true;
            continue;
        }
        for (std::size_t j=0;j<size;++j) {
            const auto element=itanium_slot(View(pack[j],pack[j+1]),sysv);
            append(reference ? ItaniumSlot{ItaniumType::Integer,64} : element);
        }
    }
    if (incompatible) return {{},true};
    if (records && !ordered) *records={};
    if (missing) return !sysv && layout.extended_win64() ? InputEncoding{{},true} : InputEncoding{};
    return {layout};
}

CallInputs gnu_inputs(View name,CallEnd &end) {
    // The exception runtime takes only pointers and a Win64 size_t.
    // These contracts apply to verified C++ ABI imports, never local
    // routines that happen to use the same spelling.
    if (name.starts_with("__cxa_")) {
        CallInputs result;
        if (name=="__cxa_throw") {
            end=CallEnd::Unwinds;
            result.count=3;
        } else if (name=="__cxa_rethrow") end=CallEnd::Unwinds;
        else if (name=="__cxa_allocate_exception" || name=="__cxa_free_exception" ||
                 name=="__cxa_begin_catch" || name=="__cxa_get_exception_ptr" ||
                 name=="__cxa_guard_acquire" || name=="__cxa_guard_release" ||
                 name=="__cxa_guard_abort") result.count=1;
        else if (name!="__cxa_end_catch") return {};
        std::fill_n(result.bits.begin(),result.count,64u);
        result.resolved=result.encoded=true;
        return result;
    }
    // This is the same fixed ABI declaration used by ordinary CFG recovery.
    // A known throw has no normal return even when its input layout is open.
    if (!libstdcpp_throw_abi(name).empty()) {
        end=CallEnd::Unwinds;
        const auto layout=itanium_inputs(name,false,4).layout;
        if (!layout || layout->optional_object || layout->floating ||
            std::any_of(layout->bits.begin(),layout->bits.begin()+layout->count,[](unsigned bits){return !bits;}))
            return {};
        CallInputs result;
        result.count=layout->count;
        std::copy_n(layout->bits.begin(),result.count,result.bits.begin());
        result.resolved=result.encoded=true;
        return result;
    }
    if (!name.starts_with("_Z") || name.size()<5) return {};
    // The standard <stdexcept> classes have no virtual bases. Both
    // constructor variants take exactly (this, const char *), with no VTT.
    if (name.starts_with("_ZNSt") && (name.ends_with("C1EPKc") || name.ends_with("C2EPKc"))) {
        const auto type=name.substr(5,name.size()-11);
        if (type=="11logic_error" || type=="12domain_error" || type=="16invalid_argument" ||
            type=="12length_error" || type=="12out_of_range" || type=="13runtime_error" ||
            type=="11range_error" || type=="14overflow_error" || type=="15underflow_error") {
            CallInputs result;
            result.count=2;
            result.bits[0]=result.bits[1]=64;
            result.resolved=result.encoded=true;
            return result;
        }
    }
    const auto op=name.substr(2,2);
    const auto arguments=name.substr(4);
    // Global allocation/deallocation operators have a language-specified
    // pointer/void return. Their Win64 GNU ABI encodes size_t as y and
    // void* as Pv. Parse all extra operands with the normal ABI decoder.
    if (op=="nw" || op=="na") {
        if (!arguments.starts_with('y')) return {};
    } else if (op=="dl" || op=="da") {
        if (!arguments.starts_with("Pv")) return {};
    } else return {};

    const auto layout=itanium_inputs(name,false,4).layout;
    if (!layout || !layout->count || layout->optional_object || layout->floating || layout->bits[0]!=64 ||
        std::any_of(layout->bits.begin(),layout->bits.begin()+layout->count,[](unsigned bits){return !bits;}))
        return {};
    CallInputs result;
    result.count=layout->count;
    std::copy_n(layout->bits.begin(),result.count,result.bits.begin());
    result.resolved=result.encoded=true;
    return result;
}

InputEncoding input_encoding(const Image &image,U32 target,View name) {
    if (!image.sysv_abi() && image.vectorcall_entry(target)) return {{},true};
    if (image.is_macho() && name.starts_with("__Z")) name.remove_prefix(1);
    if (name.starts_with("_Z"))
        return itanium_inputs(name,image.sysv_abi(),image.sysv_abi() ? 6u : static_cast<unsigned>(EncodedInputs{}.bits.size()));
    if (name.starts_with('?') && !image.sysv_abi()) return msvc_scalar_inputs(name);
    return {};
}

enum class HelperRax : std::uint8_t { Unknown, Unchanged, Narrow };

// Transient effects for callers examined by this probe. The masks refer to
// entry GPRs whose addresses may be written through or returned in RAX.
struct InputProbe {
    CallInputs inputs;
    unsigned stored=0;
    unsigned returned=0;
    CallEnd end=CallEnd::Returns;
    bool frame_only=false;
    // Entry pointers which can reach RAX through a helper, in addition
    // to the explicit aliases in returned. No body means no exclusion.
    unsigned possible_returns=~0u;
    // Entry slots with a write and a return on separate observed paths.
    // Never join the two into a hidden-result witness in a wrapper.
    unsigned separate=0;
    // Volatile GPRs never modified on any path of a verified helper.
    unsigned untouched=0;
    // No entry bytes from these slots reached either a read or an
    // unresolved transfer in the child. Its other inputs may be open.
    unsigned unused=0;
    // A tail forwarder may inherit a prefix only if the callee reached
    // an actual return with every branch and instruction accounted for.
    bool returning_prefix=false;
    // A child stopped solely at a work limit. A normal return may
    // confirm its entry, never an inherited input or stack bound.
    bool bounded_prefix=false,normal_return=false;
    // Bytes read or overwritten beyond the four Win64 home slots.
    // Only a caller that supplied these bytes can reuse this summary.
    StackMask stack_bytes=0;
    // The import still has an int second argument. A locally defined
    // low byte supplies the entire value used by the byte operation.
    bool byte_character=false;
    // A helper returned on one arm and stopped at a Win64 interrupt on
    // another. Keep this retry hint even when reusing its open summary.
    bool deferred_stop=false;
    // A local overwrite rules out this input register. Unlike a closed
    // summary it says nothing about later aliases of incoming pointers.
    unsigned overwritten=0;
    // A tail forwarder shares its caller's incoming argument area.
    // Do not turn a child's private overwrite into an incoming read.
    bool reads_stack_only=false;
    // A complete returning body with only direct incoming reads.
    // Open register inputs prevent inheritance, but a wrapper can
    // still prove that it replaced every byte this helper consumes.
    bool local_stack_reads=false;
    // The only writes outside the helper's frame are through the
    // unchanged first pointer and cover precisely its first qword.
    bool writes_first_cell=false;
    // Volatile low 128-bit lanes left intact by the complete body.
    unsigned untouched_xmm=0;
    // Restricted to ordinary returns. This is neither an input layout
    // nor a promise that the helper has no other effects.
    HelperRax rax=HelperRax::Unknown;
    // A read of memory through an unchanged argument in the entry block
    // survives a later open edge, independently of the layout.
    unsigned entry_deref=0;
    // Positive reads under an open layout. Either a caller forwards
    // a known XMM lane, or a bounded prefix witnesses one exact GPR
    // width without closing the caller's setup requirement.
    std::array<std::uint8_t,4> helper_bits{};
    std::uint8_t helper_vectors=0;
    // Every returning path has a checked bank, no inherited stack
    // parameter and a RET or a transfer to another such routine.
    bool closed_return=false;
    // The low return byte is supplied on every ordinary exit.
    // This is stronger than a checked parameter list (void returns).
    bool supplies_rax=false;
    bool scalar_import=false;
    bool header_parameters=false;
    // A shorter child walk can add observed reads, but cannot turn
    // a move into a consumer of an otherwise unobserved register.
    bool limited=false;
    // A relative may-write interval per incoming Win64 GPR. Only use
    // it to reject a read. An absent interval proves nothing.
    struct Span {
        int first=INT_MAX,last=INT_MIN;
        std::uint64_t bytes=0;
        void include(Span other) {
            if (other.first>=other.last) return;
            const int start=std::min(first,other.first);
            last=std::max(last,other.last);
            // Keep disjoint holes whenever a byte bitmap suffices.
            if (last-start<=64)
                bytes=(bytes ? bytes<<(first-start) : 0)|(other.bytes<<(other.first-start));
            first=start;
        }
        StackMask incoming(int base) const {
            if (first>=last) return {};
            const auto offset=first+base-40;
            const auto lo=std::max(0,offset);
            const auto hi=std::min(stack_span,last+base-40);
            if (lo>=hi) return {};
            if (last-first<=64) {
                if (offset<=0) return {bytes>>(-offset)};
                if (offset>=64) return {0,bytes<<(offset-64)};
                return {bytes<<offset,bytes>>(64-offset)};
            }
            if (hi-lo<=64) return StackMask::bytes(lo,hi-lo);
            return StackMask::bytes(lo,64)|StackMask::bytes(lo+64,hi-lo-64);
        }
    };
    std::array<Span,AbiDescriptor::win.size()> writes{};
    unsigned first_load=0;
};

// Called only after runtime_inputs established both provider and symbol.
// These classifications describe the low return byte. Only an actual
// integer result rules out a forwarded pointer on an otherwise open tail.
WinImportResult import_result(View symbol) {
    if (symbol=="malloc" || symbol=="calloc") return WinImportResult::Allocation;
    if (symbol=="realloc" || symbol=="getenv" || symbol=="_wgetenv" || symbol=="_errno" ||
        symbol=="fopen" || symbol=="_wfopen" || symbol=="memcpy" || symbol=="memset" ||
        symbol=="memmove" || symbol=="GetCurrentProcess" || symbol=="GetCurrentThread" ||
        symbol=="GetModuleHandleA" || symbol=="GetModuleHandleW" || symbol=="GetProcAddress" ||
        symbol=="LoadLibraryA" || symbol=="LoadLibraryW" || symbol=="LoadLibraryExA" ||
        symbol=="LoadLibraryExW" || symbol=="TlsGetValue" || symbol=="pthread_self")
        return WinImportResult::Pointer;
    if (symbol=="strlen" || symbol=="memcmp" || symbol=="GetCurrentThreadId" ||
        symbol=="GetCurrentProcessId" || symbol=="GetCurrentProcessorNumber" ||
        symbol=="GetLastError" || symbol=="GetTickCount" || symbol=="GetTickCount64" ||
        symbol=="TlsAlloc" || symbol=="TlsFree" || symbol=="TlsSetValue" ||
        symbol=="QueryPerformanceCounter" || symbol=="QueryPerformanceFrequency" ||
        symbol=="GetTimeZoneInformation" || symbol=="GetDynamicTimeZoneInformation" ||
        symbol=="FreeLibrary" || symbol=="CloseHandle" || symbol=="FindClose" ||
        symbol=="GetThreadId" || symbol=="GetProcessId" || symbol=="GetFileType" ||
        symbol=="SetEvent" || symbol=="ResetEvent" || symbol=="ReleaseMutex" ||
        symbol=="GetKeyState" || symbol=="GetAsyncKeyState" || symbol=="GetKeyboardState" ||
        symbol=="ClipCursor" || symbol=="GetClipCursor" || symbol=="GetCursorPos" ||
        symbol=="MapVirtualKeyA" || symbol=="MapVirtualKeyW" || symbol=="ToUnicode" ||
        symbol=="GetProcessTimes" || symbol=="GetThreadTimes" ||
        symbol=="MultiByteToWideChar" || symbol=="WideCharToMultiByte" ||
        symbol=="clock_gettime32" || symbol=="clock_gettime64" ||
        symbol=="clock_getres32" || symbol=="clock_getres64") return WinImportResult::Scalar;
    return WinImportResult::Unknown;
}
// A verified import is a fact about this image, independent of which
// local bodies consumed the caller's remaining analysis allowance.
// Keep direct thunks and memory-indirect imports on the same contract
// path, even inside helpers where no further body can be opened.
enum class ImportSite { General, OrdinaryCall };
InputProbe runtime_probe(View name,WinImportResult *kind=nullptr,ImportSite site=ImportSite::General) {
    InputProbe result;
    result.inputs=runtime_inputs(name,result.end,result.byte_character);
    const bool header=site==ImportSite::OrdinaryCall && !name.empty() &&
        !result.inputs.resolved && result.end==CallEnd::Returns;
    if (header) result.inputs=win64_header_inputs(name,static_cast<unsigned>(result.inputs.stack.size()));
    result.stack_bytes=StackMask::arguments(result.inputs.stack);
    // Header declarations are input facts at a CALL only. Never
    // transfer them as verified exits or as an RAX guarantee.
    if (header) {
        result.header_parameters=result.inputs.resolved;
        return result;
    }
    const auto symbol=name.substr(name.find('!')+1);
    result.closed_return=result.inputs.resolved && result.inputs.encoded && !result.stack_bytes &&
        result.end==CallEnd::Returns && symbol!="__intrinsic_setjmp" && symbol!="__intrinsic_setjmpex";
    const auto returned=result.closed_return ? import_result(symbol) : WinImportResult::Unknown;
    if (kind) *kind=returned;
    result.supplies_rax=returned!=WinImportResult::Unknown;
    result.scalar_import=result.closed_return && result.inputs.count && result.inputs.count<=4 &&
        result.inputs.vectors==(1u<<result.inputs.count)-1;
    return result;
}
InputProbe import_probe(const Image &image,U32 target,ImportSite site=ImportSite::General) {
    const auto name=ordinary_import_thunk_name(image,target);
    if (name.empty() || (image.has_entry() && target==image.pe.entry_rva) || image.go_code(target)) return {};
    return runtime_probe(name,nullptr,site);
}
InputProbe guarded_transfer(const Image &image,U32 target,WinImportResult *kind=nullptr);

// Store completed ABI projections only. Neither the image lock nor a
// reference to an evictable slot can escape a lookup.
template<class T,unsigned Bits>
class ImageSummary {
    AbiSummaryCache<T,Bits,true> entries;
    std::mutex mutex;
public:
    std::optional<T> find(U32 target,unsigned limit,unsigned &remaining,AbiId abi=AbiId::Win64) {
        std::lock_guard lock(mutex);
        if (const auto *hit=entries.find({target,abi},limit,remaining)) return *hit;
        return {};
    }
    void save(U32 target,unsigned limit,unsigned cost,const T &value,AbiId abi=AbiId::Win64) {
        std::lock_guard lock(mutex);
        entries.store({target,abi},limit,cost,value);
    }
};

struct Budget {
    static constexpr unsigned depth=6,target_limit=7;
    struct Summary {U32 target; unsigned level; InputProbe probe; U32 parent=UINT32_MAX;};
    struct Child {InputProbe probe; unsigned reviews,reserve;};
    using Cache=ImageSummary<Child,10>;
    Cache *nested;
    unsigned dependencies=0;
    std::array<U32,depth> active{};
    std::array<Summary,target_limit> closed{};
    unsigned count=0,inherited=0;
    static constexpr unsigned instruction_limit=1536,capacity=instruction_limit+target_limit;
    unsigned instructions=instruction_limit,targets=target_limit,reviews=0;
    // An independent check owns its existing allowance. Record what it
    // spent even on rejection, without taking work from its siblings.
    Budget *parent=nullptr;
    unsigned offered=capacity;
    explicit Budget(Cache *cache):nested(cache) {}
    Budget(Budget &outer,unsigned work,unsigned calls=0)
        :nested(calls ? outer.nested : nullptr),instructions(work),targets(calls),
         parent(&outer),offered(work+calls) {}
    Budget(const Budget &)=delete;
    Budget &operator=(const Budget &)=delete;
    ~Budget() {if (parent) parent->reviews+=spent();}
    unsigned spent() const {return offered-instructions-targets+reviews;}
    void rows(unsigned n) {
        const auto ordinary=std::min(instructions,n);
        instructions-=ordinary;
        reviews+=n-ordinary;
    }
    unsigned cycles=0;
    // A repeated helper can cost more than all remaining paths.
    // Record exact target and depth pairs on the normal walk. Reuse
    // open results only on a retry of a still unresolved root.
    bool coalesce=false,repeated=false;
    // Only the caller-facing root can use the feasible layout. Children
    // retain the ordinary, context-independent summary and cache key.
    std::optional<InputProbe> *guarded=nullptr;
    bool check_child_stop=false,optional_void=false;
    U32 stack_tail=0;
    // A physical observation at the root. Keep this out of child
    // summaries and out of every ordinary prototype decision.
    WinCallTrial context;
    std::uint16_t context_floating=0;
    WinStackUse stack_use;
    void refine_stack(WinStackUse more,bool independent) {
        if (!independent || !more) {
            stack_use={};
            return;
        }
        if (stack_use) {
            // A second walk can add uses. It cannot pick the more
            // convenient bank, lose a direct read or shrink a slot.
            for (unsigned i=0;i<4;++i) {
                if (!stack_use.bits[i]) continue;
                const auto bit=1u<<i;
                if (((more.vectors^stack_use.vectors)&bit) || !more.bits[i] ||
                    (!(stack_use.relayed&bit) && (more.bits[i]<stack_use.bits[i] || (more.relayed&bit)))) {
                    stack_use={};
                    return;
                }
            }
            for (unsigned i=0;i<stack_use.count;++i) {
                if (more.stack[i]<stack_use.stack[i]) {
                    stack_use={};
                    return;
                }
            }
            if (more.declared!=stack_use.declared ||
                (more.declared && (more.count!=stack_use.count || more.floating!=stack_use.floating))) {
                stack_use={};
                return;
            }
            more.recheck|=stack_use.recheck;
            more.check_return|=stack_use.check_return;
            // An extension can disprove an apparent output address
            // by reaching a scalar exit or reading the old object.
        }
        stack_use=more;
    }
    // Order retries by positive evidence. A missing position in one
    // pass cannot disprove a read in another. Incompatible banks must
    // not be merged, even when both give the same argument count.
    static constexpr bool covers(const WinCallTrial &upper,const WinCallTrial &lower) {
        if (lower.vectors&~upper.vectors) return false;
        for (unsigned i=0;i<lower.bits.size();++i) {
            if (!lower.bits[i] || (lower.required&(1u<<i))) continue;
            const auto slot=1u<<i;
            // A direct read may refine a copy of unknown usage, even
            // to a narrower width. Dropping the slot cannot do so.
            if (!upper.bits[i] || (upper.required&slot) || ((upper.vectors^lower.vectors)&slot) ||
                (upper.relayed&~lower.relayed&slot)) return false;
            if (lower.bits[i]>upper.bits[i] && !(lower.relayed&~upper.relayed&slot)) return false;
        }
        for (unsigned i=0;i<lower.stack.size();++i)
            if (lower.stack[i]>upper.stack[i]) return false;
        return true;
    }
    void include(const WinCallTrial &trial,std::uint16_t floating,bool independent=true) {
        if (independent && (!context || (!(context_floating&~floating) && covers(trial,context)))) {
            context=trial;
            context_floating=floating;
        } else if ((floating&~context_floating) || !covers(context,trial)) context={};
    }
    unsigned probes=0;
    std::array<std::uint64_t,target_limit> unresolved{};
    void remember(U32 target,const InputProbe &result,unsigned independent_level=0,U32 parent=UINT32_MAX) {
        // Even an unresolved helper can consume the whole budget if
        // several arms repeat it. Reuse its observations (including any
        // stack requirements) only at the same depth and only when it
        // consulted no descendant. Each caller checks its own writes.
        if (nested && !coalesce && independent_level && !result.inputs.resolved && !result.stack_bytes) {
            const auto key=(std::uint64_t(target)<<8)|independent_level;
            if (std::find(unresolved.begin(),unresolved.begin()+probes,key)!=unresolved.begin()+probes)
                repeated=true;
            else if (probes<unresolved.size()) unresolved[probes++]=key;
        }
        if ((result.inputs.resolved || (independent_level && (result.stack_bytes || coalesce))) && count<closed.size())
            closed[count++]={target,independent_level,result,parent};
    }
};

static_assert([] {
    WinCallTrial prefix{{64,32,64}},copy=prefix,read=prefix;
    copy.bits[3]=64;
    copy.relayed=8;
    read.bits[3]=32;
    return !Budget::covers(prefix,copy) && Budget::covers(copy,prefix) &&
           Budget::covers(read,copy) && !Budget::covers(copy,read);
}());

InputProbe inspect(const Image &image,U32 target,Budget &budget,unsigned depth,bool *skipped=nullptr,
                   U32 *forward=nullptr);

// A saved-register contract and a strictly descending page walk share
// a single frozen instruction sequence. Only the latter may justify a
// non-wrapping allocation. Neither branch targets nor instruction ends
// are reconstructed from a private decoder here.
enum class ProbeNeed { Preserved, Descent };
bool stack_helper(const Image &image,U32 target,ProbeNeed need=ProbeNeed::Preserved,
                  unsigned bound=96,bool *saves_only=nullptr) {
    const bool descend=need==ProbeNeed::Descent;
    if (descend && !windows_user_subsystem(image.pe.subsystem)) return false;
    const auto n=unsigned(std::min<std::size_t>({image.at(target,true).size(),bound,96}));
    if (!n || target>UINT32_MAX-n) return false;
    const auto body=AbiBody::read(image,{target,target+n},n,LocalBody::Leaf,0);
    if (!body->graph || body->resume || !body->partial.empty()) return false;
    const auto &cfg=*body->graph;
    constexpr auto rsp=ZYDIS_REGISTER_RSP,rax=ZYDIS_REGISTER_RAX,rcx=ZYDIS_REGISTER_RCX;
    unsigned index=0;
    U32 pos=target;
    MicroOp op;
    const auto next=[&](ZydisMnemonic expected=ZYDIS_MNEMONIC_INVALID,bool segment=false) {
        while (index<cfg.instructions.size()) {
            const auto &flow=cfg.instructions[index++];
            if (flow.ip!=pos) return false;
            op=cfg.micro_ir().read(image,pos,flow.length);
            if (!op || op.ins->address_width!=64 || (op.ins->attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
                (!segment && (op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
            pos+=flow.length;
            const auto m=op.ins->mnemonic;
            if (m!=ZYDIS_MNEMONIC_NOP && m!=ZYDIS_MNEMONIC_ENDBR64)
                return expected==ZYDIS_MNEMONIC_INVALID || m==expected;
        }
        return false;
    };
    const auto reg=[&](unsigned i,Reg r) {
        return i<op.ins->operand_count_visible && op.operands[i].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.operands[i].reg.value==r;
    };
    const auto mem=[&](unsigned i,Reg base,std::int64_t disp,unsigned bits=64) {
        if (i>=op.ins->operand_count_visible) return false;
        const auto &v=op.operands[i];
        return v.type==ZYDIS_OPERAND_TYPE_MEMORY && (!bits || v.size==bits) &&
            v.mem.base==base && v.mem.index==ZYDIS_REGISTER_NONE && v.mem.disp.value==disp;
    };
    const auto imm=[&](std::optional<std::int64_t> value={}) {
        return op.ins->operand_count_visible==2 && op.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (!value || op.operands[1].imm.value.s==*value);
    };
    const auto pair=[&](ZydisMnemonic m,Reg dst,Reg src) {return next(m) && reg(0,dst) && reg(1,src);};
    const auto edge=[&]{return cfg.instructions[index-1].target;};
    if (!next()) return false;
    if (op.ins->mnemonic==ZYDIS_MNEMONIC_SUB) {
        if (saves_only) *saves_only=false;
        constexpr auto end=ZYDIS_REGISTER_R10,page=ZYDIS_REGISTER_R11;
        if (!reg(0,rsp) || !imm(16) ||
            !next(ZYDIS_MNEMONIC_MOV) || !mem(0,rsp,0) || !reg(1,end) ||
            !next(ZYDIS_MNEMONIC_MOV) || !mem(0,rsp,8) || !reg(1,page) ||
            !next(ZYDIS_MNEMONIC_XOR) || !((reg(0,page) && reg(1,page)) ||
                (reg(0,ZYDIS_REGISTER_R11D) && reg(1,ZYDIS_REGISTER_R11D))) ||
            !next(ZYDIS_MNEMONIC_LEA) || !reg(0,end) || !mem(1,rsp,24) ||
            !pair(ZYDIS_MNEMONIC_SUB,end,rax) || !pair(ZYDIS_MNEMONIC_CMOVB,end,page) ||
            !next(ZYDIS_MNEMONIC_MOV,true) || !reg(0,page) || !mem(1,ZYDIS_REGISTER_NONE,16) ||
            op.operands[1].mem.segment!=ZYDIS_REGISTER_GS || !pair(ZYDIS_MNEMONIC_CMP,end,page) ||
            !next(ZYDIS_MNEMONIC_JNB)) return false;
        const auto restore=edge();
        if (!next(ZYDIS_MNEMONIC_AND) || !((reg(0,ZYDIS_REGISTER_R10W) && imm() &&
            (op.operands[1].imm.value.u&0xffff)==0xf000) || (reg(0,end) && imm(-4096)))) return false;
        const auto loop=pos;
        if (!next(ZYDIS_MNEMONIC_LEA) || !reg(0,page) || !mem(1,page,-4096) ||
            !next(ZYDIS_MNEMONIC_MOV) || !mem(0,page,0,8) || !imm(0) ||
            !pair(ZYDIS_MNEMONIC_CMP,end,page) || !next(ZYDIS_MNEMONIC_JNZ) ||
            edge()!=loop || pos!=restore ||
            !next(ZYDIS_MNEMONIC_MOV) || !reg(0,end) || !mem(1,rsp,0) ||
            !next(ZYDIS_MNEMONIC_MOV) || !reg(0,page) || !mem(1,rsp,8) ||
            !next(ZYDIS_MNEMONIC_ADD) || !reg(0,rsp) || !imm(16)) return false;
    } else {
        if (op.ins->mnemonic!=ZYDIS_MNEMONIC_PUSH || !reg(0,rcx) ||
            !next(ZYDIS_MNEMONIC_PUSH) || !reg(0,rax) || !next()) return false;
        const auto compare=[&]{return op.ins->mnemonic==ZYDIS_MNEMONIC_CMP && reg(0,rax) && imm();};
        const auto touch=[&] {
            return ((op.ins->mnemonic==ZYDIS_MNEMONIC_TEST && (reg(1,rcx) || reg(1,rax) || (!descend && imm()))) ||
                    (op.ins->mnemonic==ZYDIS_MNEMONIC_OR && imm(0))) && mem(0,rcx,0,0);
        };
        if (descend) {
            if (!compare() || !imm(4096) || !next()) return false;
        } else while (compare()) if (!next()) return false;
        if (op.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || !reg(0,rcx) || !mem(1,rsp,24,0)) return false;
        if (descend) {
            if (!next() || (op.ins->mnemonic!=ZYDIS_MNEMONIC_JB && op.ins->mnemonic!=ZYDIS_MNEMONIC_JBE)) return false;
            const auto tail=edge(),loop=pos;
            if (!next(ZYDIS_MNEMONIC_SUB) || !reg(0,rcx) || !imm(4096) || !next() || !touch() ||
                !next(ZYDIS_MNEMONIC_SUB) || !reg(0,rax) || !imm(4096) ||
                !next(ZYDIS_MNEMONIC_CMP) || !reg(0,rax) || !imm(4096) ||
                !next() || (op.ins->mnemonic!=ZYDIS_MNEMONIC_JNBE && op.ins->mnemonic!=ZYDIS_MNEMONIC_JNB) ||
                edge()!=loop || pos!=tail || !pair(ZYDIS_MNEMONIC_SUB,rcx,rax) || !next() || !touch() ||
                !next(ZYDIS_MNEMONIC_POP)) return false;
        } else {
            const auto begin=pos;
            U32 last=0;
            bool back=false,touched=false;
            for (;;) {
                if (!next()) return false;
                const auto m=op.ins->mnemonic;
                if (m==ZYDIS_MNEMONIC_POP) break;
                if (compare() || (m==ZYDIS_MNEMONIC_SUB && (reg(0,rcx) || reg(0,rax)) &&
                                  (imm() || reg(1,rax)))) continue;
                if (touch()) {touched=true;continue;}
                const auto &flow=cfg.instructions[index-1];
                if (flow.flow!=Flow::Conditional || !op.flags().read || flow.target<begin) return false;
                const auto to=cfg.index_at(flow.target);
                if (to==FunctionCFG::absent) return false;
                const auto dest=cfg.micro_ir().read(image,flow.target,cfg.instructions[to].length);
                if (!dest || dest.ins->mnemonic==ZYDIS_MNEMONIC_NOP || dest.ins->mnemonic==ZYDIS_MNEMONIC_ENDBR64)
                    return false;
                last=std::max(last,flow.target);
                back|=flow.target<flow.ip;
            }
            if (!touched || !back || last>cfg.instructions[index-1].ip) return false;
        }
        if (!reg(0,rax) || !next(ZYDIS_MNEMONIC_POP) || !reg(0,rcx)) return false;
    }
    return next(ZYDIS_MNEMONIC_RET) && !op.ins->operand_count_visible && op.ins->operand_width==64 &&
        op.ins->meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && image.contiguous_code(target,pos-target) &&
        image.readonly_section(target,pos-target,true) && (!descend || image.loader_unchanged(target,pos-target));
}

// Closing a projection can invalidate physical observations, expose
// additional homes or certify dispatches. Keep those decisions local
// until all deferred arrivals have been checked.
struct InputConclusion {
    unsigned frontier=0,require_home=0;
    bool incomplete=false,uncertain_flow=false,rejected_flow=false;
    bool input_conflict=false,physical_ready=false,observed_before_padding=false;
    std::map<U32,SwitchTable> dispatches;
};

struct InputTransfer : InputConclusion {
    static constexpr auto &win=AbiDescriptor::win;
    static constexpr unsigned limit=2048,retry_limit=2*limit;
    static constexpr int no_stack=INT32_MIN;
    static constexpr unsigned stack_limit=InputValues::stack_limit;

    const Image &image;
    const bool unix_abi;
    const std::span<const unsigned> slots;
    const std::span<const std::uint8_t> bytes;
    const U32 base;
    const unsigned extent;
    Budget &budget;
    const unsigned depth;
    const EncodedInputs *extended;
    const EncodedInputs *layout;
    const bool leaf_only;
    const bool shared_lifetime;
    const bool possible_handler;

    // A value records which bytes still come from one entry register.
    // Only copies and zero extension preserve this identity.
    struct Value {
        unsigned char origin=0;
        unsigned char bytes=0;
        bool operator==(const Value &) const=default;
    };
    struct Spill {
        int at=0;
        std::uint16_t inputs=0;
        std::uint16_t result=0;
        explicit operator bool() const {return inputs || result;}
        bool operator==(const Spill &) const=default;
    };
    struct AbiState {
        unsigned off=0;
        std::array<int,16> stack;
        WinImportRegisters imports;
        // Keep pointer candidates recovered from a helper or a local spill
        // separate from proven entry bytes used for the input widths.
        std::array<std::uint16_t,16> aliases{};
        std::array<Spill,16> saved{};
        unsigned saved_count=0;
        // Incoming stack bytes that this path has replaced. Stack
        // arguments can become temporary storage after their last use.
        StackMask replaced=0,posted=0;
        std::uint32_t home=0;
        std::uint32_t home_origins=0;
        std::uint32_t home_exposed=0;
        // A scalar was stored to its own argument home on this path.
        // This classifies an address. Never reload a value from this mask.
        std::uint32_t scalar_homes=0;
        // A dword scratch store replaced the low half of a saved GPR.
        // This describes only the slot, never its contents after escape.
        unsigned char replaced_homes=0;
        unsigned char scratch=0;
        bool frame_escaped=false;
        bool after_self_call=false,external_effect=false;
        bool unknown_direction=false;
        bool exceptional=false;
        // A run-time allocation only lowers SP. The offset for each
        // derived pointer is then an upper bound in entry coordinates,
        // never a home, incoming slot or saved-pointer identity.
        std::uint16_t bounds=0;
        bool bounded(int id) const { return id>=0 && (bounds&(1u<<id)); }
        unsigned vector=0;
        WinVectorInputs extra_xmm;
        // Per 32-bit lane, a four-bit set of original XMM arguments.
        // Whole-register copies and lane-wise masks need a later use to
        // distinguish one scalar from packed data.
        std::array<U32,16> xmm_origins{};
        void clobber_volatile_xmm() {
            // Win64 callees preserve the low 128 bits of XMM6..XMM15,
            // including when a local handler resumes the caller.
            std::fill_n(xmm_origins.begin(),6,0u);
            vector=0;
            extra_xmm={};
        }
        unsigned stored=0;
        // These writes count only when a return alias can be traced.
        unsigned forwarded_stores=0;
        unsigned passed_addresses=0;
        // A nonzero entry identifies a call result. Bit zero is a tag
        // (RAX is never an argument slot). Other bits identify the input
        // addresses that particular call could pass back to us.
        std::array<std::uint16_t,16> call_results{};
        // Exact copies of the last call result, for tests against NULL
        // and for keeping mutually exclusive helper effects separate.
        std::uint16_t copies=0,separate=0;
        // A spare volatile input across a verified call needs a direct
        // read. Its mere presence at another call isn't forwarding.
        unsigned preserved=0;
        // The old destination of a move out of RAX may survive
        // until RET without ever being consumed.
        bool swap_exit=false;
        bool operator==(const AbiState &) const=default;
    };
    // Keep small Boolean facts separate from the local zero-bit scan.
    // An assigned low byte can govern a later block or survive a call.
    // A zero low byte alone never proves a wider register zero.
    struct BranchFacts {
        // The literal mask tracks only a complete 64-bit MOV chain.
        // Its value is never used to take a branch.
        std::uint16_t zero=0,nonzero=0,whole=0,literal=0;
        void retain(unsigned mask) {
            zero&=mask;
            nonzero&=mask;
            whole&=mask;
            literal&=mask;
        }
        unsigned lost(BranchFacts next) const {
            return (zero&~next.zero)|(nonzero&~next.nonzero)|(whole&~next.whole);
        }
        static unsigned low(Reg r) {
            const auto n=gpr_number(r);
            return n<0 || (r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH) ? 0u : 1u<<n;
        }
        void assign(unsigned id,const Ins &ins,const Operand *ops,bool clear) {
            const auto bit=1u<<id;
            const auto prior=*this;
            retain(~bit);
            if (!low(ops[0].reg.value) || (ops[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return;
            const bool full=ops[0].size>=32;
            if (clear) {
                zero|=bit;
                if (full) whole|=bit;
                return;
            }
            if (ins.operand_count_visible!=2 ||
                (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX)) return;
            if (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (ops[0].size==64) literal|=bit;
                if (ops[1].imm.value.u&255) nonzero|=bit;
                else {
                    zero|=bit;
                    if (full && !ops[1].imm.value.u) whole|=bit;
                }
            } else if (ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto src=low(ops[1].reg.value);
                if (ops[1].size==64 && (prior.literal&src)) literal|=bit;
                if (prior.nonzero&src) nonzero|=bit;
                if (prior.zero&src) {
                    zero|=bit;
                    if (full && ((prior.whole&src) || ops[1].size==8)) whole|=bit;
                }
            }
        }
        std::optional<bool> equal(const Ins &ins,const Operand *ops,bool local_zero) const {
            if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
            const auto r=ops[0].reg.value;
            if (ins.mnemonic==ZYDIS_MNEMONIC_TEST) {
                if (ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[1].reg.value!=r) return {};
            } else if (ins.mnemonic!=ZYDIS_MNEMONIC_CMP || ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                ops[1].imm.value.u) return {};
            if (local_zero) return true;
            const auto bit=low(r);
            if (nonzero&bit) return false;
            if ((ops[0].size==8 ? zero : whole)&bit) return true;
            return {};
        }
    };
    struct State : AbiState {
        BranchFacts facts;
        // No extra paths for formatting. A queued join keeps only
        // origins shared by all predecessors seen before its visit.
        StackScalars::Local stack_values;
        std::array<Value,16> values{};
        unsigned flags=ZYDIS_CPUFLAG_DF;
        unsigned narrow_values=0;
        // Entry object whose pre-existing field is still in RAX.
        unsigned field_result=0;
        // A pointer loaded through an object may back a tail call.
        // Its address and its value are different facts.
        std::uint16_t member=0,address=0;
        void retain_members(unsigned mask) {
            member&=mask;
            address&=mask;
        }
        // Nonzero only at the entry to a repeated local store loop.
        U32 repeated_store=0;
        StackMask outgoing=0;
    };

    std::array<unsigned,16> reads{};
    unsigned initial_args=0;
    // Shared by all additional no-read proofs in one outer pass.
    unsigned silent_work=512;
    unsigned late_work=128,late_targets=4;
    bool used_late_helper=false;
    unsigned untouched=0,untouched_xmm=0;
    unsigned nonvolatile=0;
    unsigned surviving_inputs=0;
    StackMask stack_bytes=0;
    unsigned written_slots=0,addressed_slots=0;
    bool scalar_slot_writes=true;
    StackMask consumed_outgoing=0,merged_outgoing=0;
    StackMask self_supplied=~StackMask{},self_union=0;
    std::array<std::uint8_t,4> exposed_reads{};
    unsigned scratch_homes=0,reused_homes=0;
    U32 non_scratch_writes=0;
    std::array<std::uint8_t,4> scalar_reads{};
    unsigned scalar_vectors=0,pending_vectors=0,typed_vectors=0;
    StackScalars stack_scalars;
    bool scalar_helper=false,deferred_scalar=false;
    int scratch_at=no_stack;
    bool has_lane_copies=false;
    unsigned remaining=480,revisited=0;
    bool exit_seen=false;
    bool deferred_stop=false;
    bool normal_exit=false;
    bool self_call=false,independent_return=false;
    bool direct_tail=false;
    bool verified_tail=false,all_tails_closed=true,all_tails_fresh=true;
    bool unknown_result_call=false,returns_call_result=false;
    bool only_scalar_imports=true;
    bool open_tail=false,bounded_tails=true,tail_return=false;
    bool stack_overwrite=false;
    bool inherited_stack=false;
    bool unverified_tail=false;
    U32 stack_tail=0;
    bool bounded_callee=false;
    bool stack_argument_address=false;
    bool shared_stack=false;
    bool uses_fixed_import=false;
    unsigned stored_inputs=0;
    unsigned direct_stores=0;
    unsigned output_echo=(1u<<1)|(1u<<2),prior_contents=0;
    unsigned returned_inputs=0;
    unsigned possible_returns=0;
    bool return_storage=false;
    bool uncertain_return=false;
    bool return_entry_pointer=false;
    unsigned indirect_return_storage=0;
    unsigned field_exits=0;
    bool narrow_exit=false;
    bool changed_rax=false,wide_exit=false,derived_width=false;
    U32 rax_tail=0,rax_branch=0;
    bool literal_exit=false;
    bool independent_scalar_exit=false;
    bool unchanged_rax_exit=false,inherited_result=false;
    bool partial_rax_exit=false,inherited_bytes=false;
    bool unsupported_vectors=false;
    std::uint8_t reused_slot_vectors=0;
    unsigned high_reads=0;
    unsigned low_reads=0;
    bool deferred_vectors=false;
    bool inconsistent_decode=false;
    bool entry_prefix=true,take_entry_reads=false;
    unsigned entry_read32=0,step_read32=0;
    // Separate initial-path evidence; the legacy aggregate remains unchanged.
    unsigned cutoff_read32=0;
    bool local_cutoff=false;
    bool refine=false,can_refine=false,local_tables=false,exhausted=false,unknown_jump=false;
    unsigned forwarded32=0,forwarded64=0;
    std::array<std::uint8_t,4> passed_homes{};
    // A same-position restore can support a fresh caller setup, but
    // an earlier conditional write leaves the saved origin uncertain.
    unsigned restored_inputs=0,restored_wide=0,conditional_inputs=0;
    struct DeferredInput {
        U32 target,site;
        unsigned char source,slot,bytes;
    };
    std::vector<DeferredInput> deferred_inputs;
    unsigned observed_moves=0;
    unsigned entry_deref=0,passed_deref=0;
    unsigned displaced=0;
    bool needs_cleanups=false,cleanup_unwinds=false;
    bool terminal_import=false,tail_transfer=false;
    bool padded_fallthrough=false;
    const ExceptionPaths *cleanups=nullptr;

    static constexpr unsigned initial_paths=40,refined_paths=128,refined_steps=960;
    static constexpr unsigned max_paths=512;
    unsigned path_limit=refined_paths;
    State initial{};
    AbiBody::Ptr body;
    const FunctionCFG *graph=nullptr;
    AbiArrivals<State,true> arrivals;
    std::vector<std::pair<unsigned,State>> delayed;
    struct Point : AbiArrivals<State,true>::Slot {
        std::optional<int> height;
        std::optional<std::uint16_t> killed;
    };
    std::vector<Point> points;
    unsigned pending_rows=0;
    bool dispatch_replay=false,computed_exit=false,guarding=false;
    bool member_tails=false;
    // A local write is a loop candidate only on the current linear path.
    struct CursorStore { U32 ip=0; int id=-1,offset=0; } cursor;

    InputTransfer(const Image &im,std::span<const std::uint8_t> data,U32 target,unsigned length,Budget &work,
          unsigned level,const EncodedInputs *prototype,bool inferred_leaf,bool lifetime_alias,bool has_handler) :
        image(im),unix_abi(im.sysv_abi()),slots((unix_abi ? sysv64_abi : win64_abi).gprs),
        bytes(data),base(target),extent(length),budget(work),depth(level),
        extended(!unix_abi && prototype && prototype->extended_win64() ? prototype : nullptr),
        layout(extended ? nullptr : prototype),leaf_only(inferred_leaf),shared_lifetime(lifetime_alias),possible_handler(has_handler) {
        guarding=!level && !prototype && !unix_abi && !lifetime_alias && work.guarded;
        auto &entry=initial;
        for (auto reg:slots) initial_args|=1u<<reg;
        if (depth && !unix_abi) {
            untouched=initial_args|(3u<<10);
            untouched_xmm=0x3f;
            first_cell_only=depth==1 && !prototype && !shared_lifetime && !possible_handler;
        }
        nonvolatile=(1u<<3)|(1u<<5)|(0xfu<<12);
        if (!unix_abi) nonvolatile|=3u<<6;
        // RAX, R10 and R11 can carry nonstandard live inputs. SysV AL
        // also carries the vector-register count at a variadic boundary.
        for (unsigned reg=0;reg<16;++reg) if ((initial_args|nonvolatile|1u|(3u<<10))&(1u<<reg))
            entry.values[reg]={static_cast<unsigned char>(reg+1),255};
        entry.stack.fill(no_stack);
        entry.stack[4]=0;
        // Win64 tracks the four 32-bit parts of each possible XMM input
        // separately, one byte per part. SysV keeps its eight register bits.
        entry.vector=unix_abi ? 0xffu : 0x0f0f0f0fu;
        if (!unix_abi) entry.extra_xmm=WinVectorInputs::entry();
    }

    bool frame_only=true,first_cell_only=false;
    decltype(InputProbe::writes) writes{};
    StackMask touched;
    unsigned first_load=0;

    static unsigned homed_arguments(const State &s) {
        unsigned inputs=0;
        const auto stored=s.home_origins|s.home_exposed;
        if (!stored) return inputs;
        for (unsigned i=0;i<std::size(win);++i)
            if ((stored>>(i*8))&255) inputs|=1u<<win[i];
        return inputs;
    }

    static void expose_home(State &s,U32 mask=~0u) {
        s.home_exposed|=s.home_origins&mask;
        s.home_origins&=~mask;
    }

    void retain_alternatives(const State &s) {
        if (!layout || !layout->optional_object) return;
        for (const auto &v:s.values) if (v.origin && v.bytes) surviving_inputs|=1u<<(v.origin-1);
        for (auto alias:s.aliases) surviving_inputs|=alias;
        for (const auto &saved:s.saved) surviving_inputs|=saved.inputs;
        surviving_inputs|=homed_arguments(s);
    }

    void defer(const State &s,unsigned unused=0) {
        retain_alternatives(s);
        frontier|=homed_arguments(s);
        for (auto reg:slots) {
            if (unused&(1u<<reg)) continue;
            const auto &v=s.values[reg];
            if (v.origin && v.bytes) frontier|=1u<<(v.origin-1);
        }
        deferred_vectors|=s.vector!=0;
        incomplete=true;
    }
    void retain_live_inputs(const State &s) {
        retain_alternatives(s);
        frontier|=homed_arguments(s);
        for (const auto &v:s.values)
            if (v.origin && v.bytes) frontier|=1u<<(v.origin-1);
        deferred_vectors|=s.vector!=0;
        incomplete=true;
    }
    void undecoded(const State &s,bool bounded=false) {
        retain_live_inputs(s);
        uncertain_flow=true;
        rejected_flow|=!bounded;
    }
    // On a retry, two paths can differ only in a scratch value that the
    // continuation replaces. Check both sides of a local conditional.
    // Never infer a kill from a partial or conditional write.
    unsigned killed_before_read(unsigned off,unsigned watch=0,unsigned lanes=0) {
        if (!graph || off>=bytes.size()) return 0;
        const auto index=graph->index_at(base+off);
        if (index==FunctionCFG::absent) return 0;
        // A local kill belongs to the same frozen instruction as the
        // frame height. A missing successor is unknown. Reuse only the
        // fixed 32-step result, never a lane-specific CMOV question.
        auto &cached=points[index].killed;
        if (!watch && cached) return *cached;
        const auto allowed=watch ? 48u : 32u;
        unsigned left=allowed;
        const auto mask=watch ? watch : 0xffffu&~(1u<<4);
        const auto result=killed(*graph,{base+off,base+U32(bytes.size())},left,mask,watch ? 3u : 2u,lanes);
        budget.reviews+=allowed-left;
        if (!watch) cached=static_cast<std::uint16_t>(result);
        return result;
    }

    // A call into an open helper is safe for an input only when that
    // helper excludes it AND the continuation overwrites it before use.
    // Volatility alone supplies neither fact.
    unsigned silent_inputs(U32 target,unsigned &left,unsigned levels,unsigned wanted) const {
        if (!target || target==base || !left || !wanted) return 0;
        const auto piece=image.runtime_piece(target);
        if (!piece || piece->entry!=target || piece->begin!=target || !piece->win64_unwind ||
            piece->entry_end!=piece->end || piece->end<=target || piece->handler_flags ||
            piece->handler || piece->handler_data || image.go_code(target)) return 0;
        const auto n=std::min(piece->end-target,limit);
        if (image.at(target,true).size()<n || !image.readonly_section(target,n,true) ||
            !image.contiguous_code(target,n)) return 0;
        const FlowRange range{target,target+n};
        const auto listing=AbiBody::read(image,range,left,LocalBody::Branches,0);
        const auto decoded=unsigned(listing->ops.size());
        if (!listing->graph || decoded>left) {
            left-=std::min(left,std::max(1u,decoded));
            return 0;
        }
        return killed(*listing->graph,range,left,wanted,12,0,levels);
    }

    unsigned killed(const FunctionCFG &cfg,FlowRange range,unsigned &left,unsigned mask,unsigned forks,
                    unsigned lanes,std::optional<unsigned> levels={}) const {
        using Row=KilledInput<unsigned,12>;
        Row root(mask);
        unsigned unseen=levels ? unsigned(cfg.instructions.size()) : 0;
        std::vector<bool> seen(unseen);
        AbiBudget steps{left},edges{8u*left+3u*std::min(2u*left,unsigned(cfg.parents.size()))+1};
        const auto apply=[&](Row &row,unsigned i,unsigned &remaining) {
            if (unseen && !seen[i]) {
                seen[i]=true;
                --unseen;
            }
            const auto &at=cfg.instructions[i];
            const auto op=cfg.micro_ir().read(image,at.ip,at.length);
            if (!op) return row.unknown();
            const auto &ins=*op.ins;
            const auto *args=op.operands.data();
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_width==64) {
                // A selected nonvolatile value must actually be restored.
                if (lanes && (mask&nonvolatile)) return row.unknown();
                row.apply(1u,~1u);
                return;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) return;
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR ||
                cat==ZYDIS_CATEGORY_UNCOND_BR) {
                if (ins.operand_count_visible!=1 || args[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                    !args[0].imm.is_relative || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN)
                    return row.unknown();
                const auto next=std::int64_t(at.ip)+ins.length;
                const auto target=next+args[0].imm.value.s;
                if (cat!=ZYDIS_CATEGORY_CALL && target>=range.start && target<*range.end) {
                    if (!visible_data(ins) || counter_branch(ins) || (!levels && target<next))
                        return row.unknown();
                    row.conditional=cat==ZYDIS_CATEGORY_COND_BR;
                    return;
                }
                if (!levels || !*levels || target<=0 || target>UINT32_MAX || !args[0].imm.value.s ||
                    remaining<=unseen || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    (cat!=ZYDIS_CATEGORY_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return row.unknown();
                // Pay once for every reached row and reserve all decoded
                // but as yet unvisited rows before descending into a child.
                unsigned available=remaining-unseen;
                const auto silent=silent_inputs(static_cast<U32>(target),available,*levels-1,row.live);
                remaining=available+unseen;
                row.apply(~silent,cat==ZYDIS_CATEGORY_CALL ? 0u : silent);
                return;
            }
            if (cat==ZYDIS_CATEGORY_RET || micro::opaque(ins) || !ins.operand_count_visible ||
                (!visible_data(ins) && ins.mnemonic!=ZYDIS_MNEMONIC_POP &&
                 ins.mnemonic!=ZYDIS_MNEMONIC_PUSH)) return row.unknown();
            const auto regs=op.gprs();
            unsigned read=zero(ins,args) || full_mask(ins,args) ? 0u : regs.read;
            if (lanes && (read&mask)) {
                auto bits=op.gpr(std::countr_zero(mask)).read;
                unsigned used=0;
                for (unsigned k=0;bits;++k,bits>>=8) if (bits&255) used|=1u<<k;
                if (used && !(used&lanes)) read&=~mask;
            }
            unsigned writes=0;
            for (auto bits=regs.written&row.live;bits;bits&=bits-1) {
                const auto id=std::countr_zero(bits);
                if (op.gpr(id).replaced==UINT64_MAX) writes|=1u<<id;
                else if (!lanes) read|=1u<<id;
            }
            row.apply(read,writes);
        };
        const auto solved=solve_liveness(cfg,cfg.index_at(range.start),root,steps,edges,apply);
        const auto paid=steps.spend(unseen);
        left=steps.remaining;
        return solved && paid ? root.killed[forks] : 0u;
    }
    bool needs_narrow(const State &a,const State &b) const {
        return !stack_bytes && !narrow_exit &&
            (self_call || indirect_return_storage || a.stored || b.stored);
    }
    bool covered_state(const State &old,State incoming) {
        // Use one real incoming state. Combining the stores from two
        // different arms could manufacture a return alias. A path with
        // a superset of pending writes/escapes already tests each such
        // alias, as long as all the live sources remain identical.
        if ((incoming.stored&~old.stored) || (incoming.forwarded_stores&~old.forwarded_stores) ||
            (incoming.passed_addresses&~old.passed_addresses) || (incoming.vector&~old.vector) ||
            !old.extra_xmm.covers(incoming.extra_xmm)) return false;
        incoming.stored=old.stored;
        incoming.forwarded_stores=old.forwarded_stores;
        incoming.passed_addresses=old.passed_addresses;
        incoming.vector=old.vector;
        incoming.extra_xmm=old.extra_xmm;
        const auto dead=killed_before_read(old.off);
        // A narrow exit or an existing field can rule out a hidden
        // result pointer. Keep the path providing that evidence until
        // observed. Stack layouts always reject possible result storage.
        if ((needs_narrow(old,incoming) && (incoming.narrow_values&~old.narrow_values&~dead)) ||
            (!(dead&1u) && (incoming.field_result&~old.field_result))) return false;
        incoming.bounds=(incoming.bounds&~dead)|(old.bounds&dead);
        incoming.copies=(incoming.copies&~dead)|(old.copies&dead);
        incoming.preserved=(incoming.preserved&~dead)|(old.preserved&dead);
        for (auto mask=dead;mask;mask&=mask-1) {
            const auto reg=std::countr_zero(mask);
            incoming.stack[reg]=old.stack[reg];
            incoming.aliases[reg]=old.aliases[reg];
            incoming.call_results[reg]=old.call_results[reg];
            incoming.values[reg]=old.values[reg];
            incoming.imports.slots[reg]=old.imports.slots[reg];
        }
        incoming.imports.live=(incoming.imports.live&~dead)|(old.imports.live&dead);
        // Alias masks describe possible returns, not observed argument
        // reads. One path must cover every alias at its actual location.
        // Never union two paths or equate a call result to a direct copy.
        for (unsigned j=0;j<old.values.size();++j) {
            if ((incoming.call_results[j]&~old.call_results[j]) ||
                (incoming.aliases[j]&~old.aliases[j])) return false;
        }
        incoming.call_results=old.call_results;
        incoming.aliases=old.aliases;
        if ((incoming.saved_count || old.saved_count) && incoming.saved!=old.saved) {
            if (incoming.saved_count>old.saved_count) return false;
            for (const auto &slot:std::span(incoming.saved).first(incoming.saved_count)) {
                const auto other=saved_at(old,slot.at);
                if ((slot.inputs&~other.inputs) || (slot.result&~other.result)) return false;
            }
            incoming.saved=old.saved;
            incoming.saved_count=old.saved_count;
        }
        if (static_cast<const AbiState &>(old)!=incoming) return false;
        for (unsigned j=0;j<old.values.size();++j) {
            const auto a=old.values[j],b=incoming.values[j];
            if (a==b) continue;
            if (!a.origin || !(nonvolatile&(1u<<(a.origin-1))) ||
                (b.origin && b.origin!=a.origin) || (b.bytes&~a.bytes)) return false;
        }
        return true;
    }
    bool merge(State &old,const State &s,bool visited) {
        if (old.repeated_store!=s.repeated_store) return false;
        if (visited && ((old.member&~s.member) || (old.address&~s.address))) return false;
        // Keep register identity exact on the first pass. Retry joins
        // can retain one real state covering the other's pending uses.
        if (!refine && (old.narrow_values!=s.narrow_values || old.flags!=s.flags)) return false;
        // Before visiting a join keep only common facts. A processed
        // state can cover a later edge only if its assumptions still hold.
        const auto lost=old.facts.lost(s.facts);
        const bool can_cover=refine && !layout && !unix_abi;
        const bool witness=(needs_narrow(old,s) && (s.narrow_values&~old.narrow_values)) ||
                           (s.field_result&~old.field_result);
        if (static_cast<const AbiState &>(old)!=s || old.values!=s.values || (can_cover && witness)) {
            if (!can_cover) return false;
            if (!covered_state(old,s)) {
                // Replacement is valid only before visiting this state.
                // Outgoing writes and valid flags must hold on both arms.
                if (visited || !covered_state(s,old)) return false;
                const auto outgoing=old.outgoing&s.outgoing;
                const auto flags=old.flags&s.flags;
                const auto weaker=s.facts.lost(old.facts);
                const auto literal=old.facts.literal;
                auto values=old.stack_values;
                const auto members=old.member,addresses=old.address;
                old=s;
                old.member&=members;
                old.address&=addresses;
                old.stack_values.intersect(values);
                old.facts.retain(~weaker);
                old.facts.literal&=literal;
                old.outgoing=outgoing;
                old.flags=flags;
                return true;
            }
        }
        // Intersect writes before visiting a join. On a back edge, a
        // difference in private spills need not replay the whole loop.
        // Only a non-tail child can consume outgoing bytes. Remember
        // every assumption so a later child can invalidate this pass.
        if (visited) {
            if (guarding && lost && (lost&~killed_before_read(s.off))) return false;
            const auto weaker=old.outgoing&~s.outgoing;
            if ((old.flags&~s.flags) || (weaker && (depth || (weaker&consumed_outgoing)))) return false;
            merged_outgoing|=weaker;
            return true;
        }
        old.stack_values.intersect(s.stack_values);
        old.member&=s.member;
        old.address&=s.address;
        old.facts.retain(~lost);
        old.facts.literal&=s.facts.literal;
        old.outgoing&=s.outgoing;
        old.flags&=s.flags;
        return true;
    }
    static bool compatible(const State &a,const State &b) {
        return a.stack[4]==b.stack[4] || a.bounded(4) || b.bounded(4);
    }
    unsigned capacity() const {
        return (refine ? path_limit : initial_paths)-(guarding ? unsigned(delayed.size()) : 0u);
    }
    bool cutoff(const State &s) {
        exhausted=true;
        undecoded(s,true);
        return true;
    }
    bool missing(const State &s) {
        // A budget frontier cannot explain an earlier decode failure.
        // Truncation at a probe window, unlike a verified body end,
        // may still be resolved by a larger bounded replay.
        if (body->malformed || (body->truncated && bytes.size()==extent &&
                               !leaf_only && image.runtime_piece(base))) {
            inconsistent_decode=true;
            return false;
        }
        if (body->resume) {
            local_cutoff|=!remaining && (budget.instructions || pending_rows);
            return cutoff(s);
        }
        return false;
    }
    bool arrive(unsigned at,const State &s) {
        if (s.off>=bytes.size()) return false;
        if (at==FunctionCFG::absent) return missing(s);
        return graph->instructions[at].ip==base+s.off &&
               arrivals.offer(points[at],at,s,*this,capacity()).has_value();
    }
    bool alternative(const State &s) {
        return arrive(graph->index_at(base+s.off),s);
    }
    // The frozen graph supplies the actual successors. An unresolved
    // destination cannot silently disappear behind a verified table.
    bool local_dispatch(const State &s,unsigned at) {
        if (depth>1 || unix_abi || (leaf_only && depth) || extent!=bytes.size() || extent>UINT32_MAX-base) return false;
        if (!leaf_only) {
            can_refine=true;
            if (!refine && !local_tables) return false;
        }
        const auto ip=graph->instructions[at].ip;
        const auto table=body->switches.find(ip);
        if (table==body->switches.end()) return false;
        const auto id=graph->owner[at];
        unsigned count=0;
        graph->successors(id,[&](unsigned){++count;});
        if (!count || count!=table->second.distinct_targets) return false;
        dispatches.try_emplace(ip,table->second);
        // A proven dispatch can carry many distinct states to one
        // epilogue. Extend a replay only once, after checking all arms.
        if (dispatch_replay) {
            path_limit=max_paths;
            remaining+=refined_steps;
            dispatch_replay=false;
        }
        State branch=s;
        graph->successors(id,[&](unsigned dest) {
            const auto first=graph->blocks[dest].first;
            branch.off=graph->instructions[first].ip-base;
            if (!arrive(first,branch)) inconsistent_decode=true;
        });
        return true;
    }
    bool stack_height(unsigned index,const State &s) {
        auto &prior=points[index].height;
        if (!prior) prior=no_stack;
        // Variable storage can converge before the frame pointer is
        // restored. Every exact height at that point must still agree.
        if (s.bounded(4)) return true;
        if (*prior==no_stack) prior=s.stack[4];
        return *prior==s.stack[4];
    }
    MicroOp instruction(unsigned index) const {
        if (index>=graph->instructions.size()) return {};
        const auto &op=graph->instructions[index];
        return graph->micro_ir().read(image,op.ip,op.length);
    }
    MicroOp at_offset(unsigned off) const {
        return off<bytes.size() ? instruction(graph->index_at(base+off)) : MicroOp{};
    }

    // Lookahead starts at a frozen instruction, including an interior
    // continuation. Unlisted bytes and absent successors stay unknown.
    template<class Visit> bool suffix(unsigned off,unsigned &steps,Visit visit) const {
        if (!graph || off>=bytes.size()) return false;
        const auto allowed=steps;
        const auto end=graph->project_from(graph->index_at(base+off),steps,[&](unsigned i,const auto &flow) {
            const auto op=instruction(i);
            return op ? visit(op,flow) : Route::Reject;
        });
        if (&steps!=&budget.instructions) budget.reviews+=allowed-steps;
        return end==Route::Done;
    }

    static unsigned register_bytes(Reg reg,unsigned width) {
        if (reg>=ZYDIS_REGISTER_AH && reg<=ZYDIS_REGISTER_BH) return 2;
        return width>0 && width<=64 && width%8==0 ? (1u<<(width/8))-1 : 0;
    }
    static unsigned vector_lane(Reg r) {
        if (r>=ZYDIS_REGISTER_XMM0 && r<=ZYDIS_REGISTER_XMM7) return 1u<<(r-ZYDIS_REGISTER_XMM0);
        if (r>=ZYDIS_REGISTER_YMM0 && r<=ZYDIS_REGISTER_YMM7) return 1u<<(r-ZYDIS_REGISTER_YMM0);
        if (r>=ZYDIS_REGISTER_ZMM0 && r<=ZYDIS_REGISTER_ZMM7) return 1u<<(r-ZYDIS_REGISTER_ZMM0);
        return 0;
    }
    unsigned vector_parts(const Ins &ins,const Operand *ops,unsigned i,bool write) const {
        const auto lane=vector_lane(ops[i].reg.value);
        if (unix_abi) return lane;
        if (!(lane&15)) return 0;
        const auto all=lane*0x01010101u;
        if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.operand_count_visible==3) {
            if (ins.mnemonic==ZYDIS_MNEMONIC_CMPSS) return lane;
            if (ins.mnemonic==ZYDIS_MNEMONIC_CMPSD) return lane*0x101u;
        }
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible!=2) return all;
        // A merge preserves the untouched part without consuming it.
        // A later full-width read must still see any live entry bytes.
        const auto low=lane*0x101u,high=low<<16;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOVHLPS:return i ? high : (write ? low : 0);
        case ZYDIS_MNEMONIC_MOVLHPS:return i ? low : (write ? high : 0);
        case ZYDIS_MNEMONIC_MOVLPS:case ZYDIS_MNEMONIC_MOVLPD:return i || write ? low : 0;
        case ZYDIS_MNEMONIC_MOVHPS:case ZYDIS_MNEMONIC_MOVHPD:return i || write ? high : 0;
        case ZYDIS_MNEMONIC_MOVD:return i ? lane : all;
        case ZYDIS_MNEMONIC_MOVQ:return i ? low : all;
        case ZYDIS_MNEMONIC_MOVSS:case ZYDIS_MNEMONIC_MOVSD:
            if (!i && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) return all;
            if (!i && !write) return 0;
            return ins.mnemonic==ZYDIS_MNEMONIC_MOVSS ? lane : low;
        default:
            if ((!depth || scalar_helper) && !layout && write && !i) {
                const auto changed=xmm_write(ins,ops,15);
                if (changed.known && changed.affected==1) return lane;
                if (changed.known && changed.affected==3) return low;
            }
            return all;
        }
    }
    bool packed_store(unsigned sources,unsigned bits) {
        // Accept only complete scalar pairs from a floating unpack.
        // A high input lane, an ordinary vector or a displaced word
        // without its matching low half cannot prove two arguments.
        const auto word=sources&255u;
        const auto second=(sources>>(bits==128 ? 16 : 8))&255u;
        const auto tag=bits==128 ? 32u : 16u;
        if ((word&~15u)!=tag || (second&~15u)!=(tag|128u) ||
            !std::has_single_bit(word&15) || !std::has_single_bit(second&15)) return false;
        if (bits==128 && (((sources>>8)&255)!=word || (sources>>24)!=second)) return false;
        const auto inputs=(word|second)&15;
        if (std::popcount(inputs)!=2) return false;
        const auto width=bits/2;
        auto &first_width=scalar_reads[std::countr_zero(word&15)];
        auto &second_width=scalar_reads[std::countr_zero(second&15)];
        if ((first_width && first_width!=width) || (second_width && second_width!=width)) return false;
        first_width=second_width=static_cast<std::uint8_t>(width);
        typed_vectors|=inputs;
        scalar_vectors|=inputs;
        return true;
    }
    static constexpr unsigned unverified_word=0xc0u;
    bool packed_arithmetic(unsigned sources,unsigned bits,unsigned &carried) {
        // Distinguish a scalar replicated by SHUFPS / UNPCKLPD
        // from a packed argument. Every incoming element must be
        // made entirely of the low scalar at its original position.
        unsigned inputs=0;
        const auto tag=bits==64 ? 32u : 16u;
        constexpr auto displaced=0x80u;
        const unsigned step=bits==64 ? 16 : 8;
        for (unsigned shift=0;shift<32;shift+=step) {
            const auto part=(sources>>shift)&255u;
            if (bits==64 && ((sources>>(shift+8))&255u)!=part) return false;
            if (!part) continue;
            if (shift>=16 && bits==32 && (part==unverified_word || (part==displaced && inputs &&
                (sources&0x1010)==0x1010))) {
                // UNPCKLPS may leave untrusted words above the low
                // pair. Their arithmetic results stay untrusted all
                // the way to a discard or a conflicting wide use.
                carried|=unverified_word<<shift;
                continue;
            }
            if ((part&0x70)!=tag || !std::has_single_bit(part&15)) return false;
            inputs|=part&15;
        }
        for (auto mask=inputs;mask;mask&=mask-1) {
            auto &width=scalar_reads[std::countr_zero(mask)];
            if (width && width!=bits) return false;
            width=static_cast<std::uint8_t>(bits);
        }
        typed_vectors|=inputs;
        scalar_vectors|=inputs;
        return true;
    }
    bool scalar_input(unsigned sources,const Ins &ins,const Operand *ops,unsigned i,unsigned &carried) {
        if (unix_abi || layout || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX ||
            i>=ins.operand_count_visible) return false;
        if (depth && !scalar_helper) {
            deferred_scalar=true;
            return false;
        }
        const auto reg=ops[i].reg.value;
        if (reg<ZYDIS_REGISTER_XMM0 || reg>ZYDIS_REGISTER_XMM15) return false;
        const auto m=ins.mnemonic;
        // Compilers sometimes truncate a scalar with a packed conversion
        // and convert the integer lane back. Admit only a previously
        // consumed low scalar. Keep every unrelated word unverified so a
        // subsequent wide use cannot pass as a scalar operation.
        if (i==1 && !depth && ins.operand_count_visible==2 && ops[0].size==128 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(ops[0].reg.value)>=0) {
            constexpr auto second=unverified_word<<8;
            constexpr auto upper_pair=unverified_word*0x01010000u;
            constexpr auto upper_three=upper_pair|second;
            unsigned unknown=0;
            const auto low=sources&15u;
            if (std::has_single_bit(low) && (typed_vectors&low) && sources==low*0x01010101u) {
                const auto bits=scalar_reads[std::countr_zero(low)];
                if (bits==64 && (m==ZYDIS_MNEMONIC_CVTTPD2DQ || m==ZYDIS_MNEMONIC_VCVTTPD2DQ))
                    unknown=second;
                if (bits==32 && (m==ZYDIS_MNEMONIC_CVTTPS2DQ || m==ZYDIS_MNEMONIC_VCVTTPS2DQ))
                    unknown=upper_three;
            }
            if (sources==second && (m==ZYDIS_MNEMONIC_CVTDQ2PD || m==ZYDIS_MNEMONIC_VCVTDQ2PD))
                unknown=upper_pair;
            if (sources==upper_three && (m==ZYDIS_MNEMONIC_CVTDQ2PS || m==ZYDIS_MNEMONIC_VCVTDQ2PS))
                unknown=sources;
            if (unknown) {
                has_lane_copies=true;
                carried|=unknown;
                return true;
            }
        }
        // A legacy unary conversion, square root or scalar move can
        // preserve the upper lanes without consuming a destination input.
        // The write pass retains their origins for an actual later use.
        if (!i && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && xmm_scalar_result_bits(ins)) {
            const auto effect=xmm_write(ins,ops,15);
            if (effect.known && !effect.inputs[0]) return true;
        }
        if (i==1 && (sources&0x80808080u) && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (ops[0].size==64 || ops[0].size==128) && xmm_store_copy(ins,ops) &&
            packed_store(sources,ops[0].size)) return true;
        if ((m==ZYDIS_MNEMONIC_MOVLPS || m==ZYDIS_MNEMONIC_MOVLPD ||
             m==ZYDIS_MNEMONIC_VMOVLPS || m==ZYDIS_MNEMONIC_VMOVLPD) &&
            i==1 && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // Only the low pair reaches this store. An independent low
            // float may share the pair with locally produced data.
            if (!(sources&65535)) return true;
            // An unpack can put that scalar in the second word, or a
            // shuffle can duplicate it. Neither makes a second input.
            // The copy checks the word size but still needs a typed
            // consumer, a declaration or a typed caller definition.
            constexpr unsigned tag=16u,displaced=128u;
            const auto first=sources&255u,second=(sources>>8)&255u;
            if ((!first || (first&~15u)==tag) && (!second || (second&~15u)==(displaced|tag)) &&
                std::has_single_bit((first|second)&15u))
                return consume_scalar((first|second)&15u,1,false);
            if (sources&0xffc0) return false;
            for (auto mask=sources&15;mask;mask&=mask-1)
                if (scalar_reads[std::countr_zero(mask)]!=32) return false;
            return true;
        }
        if (m==ZYDIS_MNEMONIC_MOVLHPS && (!i || !(sources&65535))) return true;
        if ((sources&0xf0f0f0f0u) && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].size==128) {
            if (const auto width=xmm_packed_float_bits(ins))
                return packed_arithmetic(sources,width,carried);
        }
        // A bit transfer into a GPR or memory establishes position and width,
        // not the type. Keep it conditional on a later scalar use, a
        // declaration or a typed producer at this particular caller.
        const bool bits=m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_MOVQ ||
                        m==ZYDIS_MNEMONIC_VMOVD || m==ZYDIS_MNEMONIC_VMOVQ;
        if (bits && !extended && (i!=1 || (!xmm_store_copy(ins,ops) &&
            (ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(ops[0].reg.value)<0)))) return false;
        const auto parts=xmm_use_lanes(ins,ops,reg-ZYDIS_REGISTER_XMM0);
        return consume_scalar(sources,parts,!bits || extended);
    }
    bool consume_scalar(unsigned sources,unsigned parts,bool typed) {
        if (parts!=1 && parts!=3) return false;
        if (sources&(parts==1 ? 0x80u : 0x8080u)) return false;
        const auto low=sources&15;
        if (parts==3 && ((sources>>8)&15)!=low) return false;
        const auto width=parts==1 ? 32u : 64u;
        for (auto mask=low;mask;mask&=mask-1) {
            const auto slot=std::countr_zero(mask);
            if (scalar_reads[slot] && scalar_reads[slot]!=width) return false;
            scalar_reads[slot]=static_cast<std::uint8_t>(width);
        }
        scalar_vectors|=low;
        if (typed) typed_vectors|=low;
        return true;
    }
    static bool full_mask(const Ins &ins,const Operand *ops) {
        return ins.mnemonic==ZYDIS_MNEMONIC_OR && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            ops[0].size && ops[0].size<=64 && !(~ops[1].imm.value.u&fixed_width::low(ops[0].size));
    }
    static bool zero(const Ins &ins,const Operand *ops) {
        if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) return false; // May merge masked lanes.
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_XOR:case ZYDIS_MNEMONIC_SUB:case ZYDIS_MNEMONIC_XORPS:
        case ZYDIS_MNEMONIC_XORPD:case ZYDIS_MNEMONIC_PXOR:
        case ZYDIS_MNEMONIC_VXORPS:case ZYDIS_MNEMONIC_VXORPD:case ZYDIS_MNEMONIC_VPXOR:break;
        default:return false;
        }
        const auto n=ins.operand_count_visible;
        return n>=2 && ops[n-1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[n-2].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[n-1].reg.value==ops[n-2].reg.value;
    }
    static bool counter_branch(const Ins &ins) {
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_JRCXZ:case ZYDIS_MNEMONIC_JECXZ:
        case ZYDIS_MNEMONIC_LOOP:case ZYDIS_MNEMONIC_LOOPE:case ZYDIS_MNEMONIC_LOOPNE:return true;
        default:return false;
        }
    }
    bool observe(Value v,unsigned mask) {
        const auto live=v.bytes&mask;
        if (!v.origin || !live) return true;
        const auto id=v.origin-1;
        if (!(initial_args&(1u<<id))) {
            input_conflict=true;
            return false;
        }
        if (mask==2) high_reads|=1u<<id;
        if (live&1) low_reads|=1u<<id;
        const auto width=8u*std::bit_ceil(static_cast<unsigned>(std::bit_width(live)));
        reads[id]=std::max(reads[id],width);
        return true;
    }
    bool read(State &s,Reg reg,unsigned width) {
        const auto id=gpr_number(reg);
        if (id>=0 && (s.preserved&(1u<<id))) {
            s.preserved&=~(1u<<id);
            s.values[id]={static_cast<unsigned char>(id+1),255};
        }
        return id<0 || observe(s.values[id],register_bytes(reg,width));
    }
    static int stack_base(const State &s,Reg reg) {
        const auto id=gpr_number(reg);
        return id<0 ? no_stack : s.stack[id];
    }

    unsigned pointer_origins(const State &s,int id) const {
        if (id<0) return 0;
        const auto value=s.values[id];
        const auto origin=value.origin && value.bytes==255 ? 1u<<(value.origin-1) : 0;
        return (origin|s.aliases[id])&initial_args;
    }
    static Spill saved_at(const State &s,int at) {
        for (const auto &slot:std::span(s.saved).first(s.saved_count)) if (slot.at==at) return slot;
        return {};
    }
    // Keep a dense set of live aliases. Losing an entry on overflow
    // could hide a write through the returned pointer.
    static bool write_saved(State &s,int at,int end,Spill value) {
        if (!value && !s.saved_count) return true;
        for (unsigned i=0;i<s.saved_count;) {
            auto &slot=s.saved[i];
            if (slot.at<end && at<slot.at+8) {
                slot=s.saved[--s.saved_count];
                s.saved[s.saved_count]={};
            } else ++i;
        }
        if (!value) return true;
        if (s.saved_count==s.saved.size()) return false;
        value.at=at;
        s.saved[s.saved_count++]=value;
        return true;
    }
    unsigned mapped_origins(const State &s,unsigned inputs) const {
        if (!inputs) return 0;
        unsigned origins=0;
        for (auto reg:slots) if (inputs&(1u<<reg)) origins|=pointer_origins(s,reg);
        return origins;
    }

    // A Win64 aggregate result address enters in RCX, or in RDX
    // after a receiver. Filter the original entry slots, never the
    // registers used by the final store or the outgoing call. A nested
    // helper can receive its parent's destination in any position.
    unsigned result_candidates(unsigned origins) const {
        if (unix_abi || depth || layout) return origins;
        return origins&((1u<<win[0])|(1u<<win[1]));
    }

    struct HomeMove {
        Value source{};
        Value reload{};
        std::uint16_t possible_alias=0;
        bool homed=false;
        bool zero_extend=false;
        bool folded=false;
    };

    // An ordinary nested Itanium name with four explicit arguments
    // may also take an object pointer. Keep the four-register alternative
    // until the body actually reads an incoming stack argument.
    bool scalar_stack() const {
        return !unix_abi && !depth && (!layout ||
            (!shared_lifetime && layout->optional_object && layout->count==slots.size()));
    }

    // The immediate selects an integer lane of the register. The
    // memory operand still accesses one scalar at the encoded address.
    static bool integer_lane(const Ins &ins,const Operand *ops,unsigned i) {
        if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_PINSRB:case ZYDIS_MNEMONIC_PINSRW:
        case ZYDIS_MNEMONIC_PINSRD:case ZYDIS_MNEMONIC_PINSRQ:
        case ZYDIS_MNEMONIC_VPINSRB:case ZYDIS_MNEMONIC_VPINSRW:
        case ZYDIS_MNEMONIC_VPINSRD:case ZYDIS_MNEMONIC_VPINSRQ:
            return i && ops[i].actions==ZYDIS_OPERAND_ACTION_READ &&
                ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(ops[0].reg.value)>=0;
        case ZYDIS_MNEMONIC_PEXTRB:case ZYDIS_MNEMONIC_PEXTRW:
        case ZYDIS_MNEMONIC_PEXTRD:case ZYDIS_MNEMONIC_PEXTRQ:
        case ZYDIS_MNEMONIC_VPEXTRB:case ZYDIS_MNEMONIC_VPEXTRW:
        case ZYDIS_MNEMONIC_VPEXTRD:case ZYDIS_MNEMONIC_VPEXTRQ:
            return !i && ops[0].actions==ZYDIS_OPERAND_ACTION_WRITE &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(ops[1].reg.value)>=0;
        default:return false;
        }
    }

    // A generic vector load can fetch padding or dead lanes. Count
    // adjacent slots only for a complete, unchanged copy into the
    // outgoing argument area. Across a call only the low 128 bits of
    // XMM6..XMM15 survive in the Win64 ABI.
    bool forwards_slots(const State &s,Reg source,unsigned width) const {
        const int reg=xmm_id(source);
        if (reg<0) return false;
        unsigned steps=24;
        return suffix(s.off,steps,[&](const MicroOp &op,const auto &flow) {
            if (flow.flow==Flow::Call)
                return width==128 && reg>=6 && reg<=15 ? Route::Fall : Route::Reject;
            const auto &ins=*op.ins;
            if (flow.flow!=Flow::Next || (width>128 && ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER))
                return Route::Reject;
            const auto *v=op.operands.data();
            if (ins.operand_count_visible==2 && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                v[0].size==width && v[0].actions==ZYDIS_OPERAND_ACTION_WRITE &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==source &&
                xmm_full_copy(ins) && xmm_store_copy(ins,v)) {
                const auto offset=v[0].mem.disp.value;
                if (frame_slot(v[0],ins.address_width) && v[0].mem.base==ZYDIS_REGISTER_RSP &&
                    offset>=32 && !(offset%8) && offset+width/8<=32+stack_span &&
                    s.stack[4]+offset+width/8<=0) return Route::Done;
            }
            const auto change=op.low_vector(reg);
            return op.gpr(4).operand!=UINT32_MAX || change.operand!=UINT32_MAX || change.written ?
                Route::Reject : Route::Fall;
        });
    }

    // A scalar reload, a forwarded vector and a restored tail all
    // observe the same entry bytes. A potentially overwritten read
    // cannot establish a width unless a clean read also covers it.
    void observe_entry(const State &s,StackMask mask) {
        const auto live=mask&~s.replaced;
        if (live&s.posted) touched|=live;
        else stack_bytes|=live;
    }

    FrameIndices frame_indices;
    bool memory(State &s,U32 ip,const Operand &op,unsigned width,bool address,const Spill *stored=nullptr,HomeMove *move=nullptr,
                bool atomic=false,bool scalar_access=false,std::uint64_t index_limit=UINT64_MAX,
                bool update=false,bool compare=false,Reg block=ZYDIS_REGISTER_NONE,U32 scalar_source=0,
                bool scalar_load=false) {
        if (!read(s,op.mem.base,width) || !read(s,op.mem.index,width)) return false;
        const auto frame=stack_base(s,op.mem.base);
        const auto index=stack_base(s,op.mem.index);
        if (frame!=no_stack && !address &&
            (op.mem.segment==ZYDIS_REGISTER_FS || op.mem.segment==ZYDIS_REGISTER_GS)) return false;
        if (!unix_abi && index!=no_stack && index>=8) {
            input_conflict=true;
            return false;
        }
        if (frame==no_stack) {
            const auto reg=gpr_number(op.mem.base);
            if (!depth && !unix_abi && !address && (op.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) {
                const auto via=pointer_origins(s,reg)|pointer_origins(s,gpr_number(op.mem.index));
                prior_contents|=via&~(s.stored|s.forwarded_stores);
            }
            if (depth==1 && !address && width==64 && reg>=0 &&
                (op.actions&ZYDIS_OPERAND_ACTION_READ) && op.mem.segment!=ZYDIS_REGISTER_FS &&
                op.mem.segment!=ZYDIS_REGISTER_GS && s.values[reg].origin==reg+1 && s.values[reg].bytes==255) {
                if (arrivals.rows.size()==1) entry_deref|=1u<<reg;
                // A helper can consume the entire input cell before
                // writing a result through that same pointer.
                if (!unix_abi && !s.external_effect && op.size==64 && op.actions==ZYDIS_OPERAND_ACTION_READ &&
                    op.mem.index==ZYDIS_REGISTER_NONE && !op.mem.disp.value) first_load|=1u<<reg;
            }
            if (!address && (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                if (depth==1 && !unix_abi) s.external_effect=true;
                frame_only=false;
                if (first_cell_only && (op.mem.base!=ZYDIS_REGISTER_RCX || op.mem.index!=ZYDIS_REGISTER_NONE ||
                    op.mem.disp.value || width!=64 || op.size!=64 || atomic ||
                    op.actions!=ZYDIS_OPERAND_ACTION_WRITE || op.mem.segment==ZYDIS_REGISTER_FS ||
                    op.mem.segment==ZYDIS_REGISTER_GS)) first_cell_only=false;
                if (s.frame_escaped) expose_home(s);
            }
            if (!address && reg>=0 && op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                const auto value=s.values[reg];
                const auto direct=value.origin && value.bytes==255 ? 1u<<(value.origin-1) : 0;
                const auto observed=pointer_origins(s,reg);
                if (depth && !unix_abi && (direct&initial_args) && width==64 &&
                    op.mem.index==ZYDIS_REGISTER_NONE && op.mem.segment!=ZYDIS_REGISTER_FS &&
                    op.mem.segment!=ZYDIS_REGISTER_GS && op.size && !(op.size%8) &&
                    op.mem.disp.value>=-int(stack_limit) && op.mem.disp.value<=int(stack_limit)+stack_span) {
                    const auto at=int(op.mem.disp.value);
                    const auto mask=fixed_width::low(std::min(64u,op.size/8u));
                    writes[win64_abi.ordinal(value.origin-1)].include({at,at+op.size/8,mask});
                }
                // An atomic read-modify-write consumes existing storage.
                // Keep it for direct return aliases, but the update alone
                // cannot establish construction of an unseen return object.
                if (atomic) s.forwarded_stores|=observed;
                else {
                    s.stored|=observed&direct;
                    s.forwarded_stores|=observed&~direct;
                }
                stored_inputs|=observed;
                direct_stores|=observed;
                s.separate&=~observed;
            }
            return true;
        }
        if (op.mem.disp.value < -int(stack_limit) || op.mem.disp.value > int(stack_limit)) return false;
        const auto at=frame+op.mem.disp.value;
        const bool bound=s.bounded(gpr_number(op.mem.base));
        // The upper endpoint can exclude incoming bytes. It cannot
        // identify a particular slot or disprove overlap with a lower one.
        if (bound && (width!=64 || (stored && *stored))) return false;
        if (op.mem.index!=ZYDIS_REGISTER_NONE) {
            // A masked index can select a byte in a local array. Check
            // the entire interval, including the final access width.
            // Variable addresses never prove a spill or outgoing slot.
            if (unix_abi || address || width!=64 || !scalar_access || !op.mem.scale ||
                !op.size || op.size%8 || at<s.stack[4] || at+op.size/8>0 ||
                (stored && *stored)) return false;
            const auto maximum=static_cast<std::uint64_t>(-at-op.size/8)/op.mem.scale;
            if (index_limit>maximum) {
                if (depth || leaf_only || shared_lifetime || possible_handler || layout || extended ||
                    extent!=bytes.size() || extent>UINT32_MAX-base) return false;
                index_limit=frame_indices.maximum(image,base,base+extent,ip,
                    static_cast<unsigned>(gpr_number(op.mem.index)),dispatches);
                if (index_limit>maximum) return false;
            }
            const auto end=at+static_cast<int>(index_limit*op.mem.scale)+op.size/8;
            if (s.scratch && end>scratch_at) return false;
            if (s.saved_count)
                for (const auto &slot:s.saved)
                    if (slot && slot.at<end && (bound || at<slot.at+8)) return false;
            if ((op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && (s.bounded(4) || end>s.stack[4]+32) && at<s.stack[4]+32+stack_span)
                s.outgoing=0;
            return true;
        }
        if (address) {
            if (bound) return at<=0;
            const bool known=at<8 || (!unix_abi && width==64 && at<=40);
            // A later argument can double as local scratch. Stop before
            // propagating its address. Only a separate read can establish
            // that slot, and only callers can corroborate the open bank.
            if (!known && !depth && !layout && !extended && !leaf_only && !unix_abi && width==64 &&
                (op.mem.base==ZYDIS_REGISTER_RSP || op.mem.base==ZYDIS_REGISTER_RBP) &&
                at>40 && at<40+stack_span && !(at%8) && !s.frame_escaped && !saved_at(s,at)) {
                addressed_slots|=1u<<((at-40)/8);
                return false;
            }
            stack_argument_address|=at>=40;
            input_conflict|=!known;
            return known;
        }
        const auto end=at+op.size/8;
        if (bound) {
            if (end>0 || !op.size || op.size%8 || (s.scratch && end>scratch_at)) return false;
            for (const auto &slot:std::span(s.saved).first(s.saved_count)) if (slot.at<end) return false;
        }
        if (end<=0) {
            if (op.actions==ZYDIS_OPERAND_ACTION_WRITE && !bound && width==64 &&
                op.mem.base!=ZYDIS_REGISTER_RSP && op.mem.base!=ZYDIS_REGISTER_RBP)
                cursor={ip,gpr_number(op.mem.base),frame};
            // Track actual writes in the current outgoing area only.
            // They precede the child's entry RSP by one return address.
            if (!unix_abi && (scalar_access || block!=ZYDIS_REGISTER_NONE) &&
                (op.actions&ZYDIS_OPERAND_ACTION_WRITE) && op.mem.base==ZYDIS_REGISTER_RSP &&
                op.mem.disp.value>=32 && op.mem.disp.value+op.size/8<=32+stack_span &&
                op.size && !(op.size%8) && (op.size<=64 || !(op.mem.disp.value%8)))
                s.outgoing|=StackMask::bytes(op.mem.disp.value-32,op.size/8);
            return bound || !(op.actions&ZYDIS_OPERAND_ACTION_WRITE) || write_saved(s,at,end,stored ? *stored : Spill{});
        }
        if (block!=ZYDIS_REGISTER_NONE && !depth && !layout && !extended && !shared_lifetime &&
            !s.frame_escaped && at>=40 && !(at%8) && end<=40+stack_span &&
            op.actions==ZYDIS_OPERAND_ACTION_READ) {
            const auto mask=StackMask::bytes(at-40,op.size/8);
            if (!(s.replaced&mask) && forwards_slots(s,block,op.size)) {
                observe_entry(s,mask);
                return true;
            }
        }
        // In a nested helper a scalar stack parameter can be supplied
        // locally by the wrapper. Keep a union over all paths in this
        // helper, but check each caller path against it separately.
        // A pointer-sized reload would need stack alias propagation.
        if (scalar_load && depth==1 && !atomic && at>=40 && end<=40+stack_span && !(at%8)) {
            // A floating load can precede the first XMM register
            // use. Only the separate scalar pass may read this slot.
            // Never use it to close an alias set or a helper layout.
            if (scalar_helper) {
                stack_bytes|=StackMask::bytes(at-40,op.size/8);
                return true;
            }
            deferred_scalar=true;
        }
        if (!unix_abi && depth && !layout && scalar_access && op.mem.base==ZYDIS_REGISTER_RSP &&
            at>=40 && end<=40+stack_span && op.size && op.size<=32 && op.size%8==0) {
            stack_bytes|=StackMask::bytes(at-40,op.size/8);
            stack_overwrite|=op.actions!=ZYDIS_OPERAND_ACTION_READ || atomic ||
                at%8+op.size/8>8;
            return true;
        }
        // At the root, reads before an overwrite establish an
        // incoming position. Later reads of a local spill do not. Keep
        // byte coverage on each path, including across loop back edges.
        if (scalar_stack() && (scalar_access || update) && !atomic &&
            (op.mem.base==ZYDIS_REGISTER_RSP || op.mem.base==ZYDIS_REGISTER_RBP) &&
            width==64 && at>=40 && end<=40+stack_span &&
            op.size>=8 && op.size<=64 && std::has_single_bit(unsigned(op.size)) &&
            at%8+op.size/8<=8 && (update || op.actions==ZYDIS_OPERAND_ACTION_READ ||
                op.actions==ZYDIS_OPERAND_ACTION_WRITE)) {
            const auto mask=StackMask::bytes(at-40,op.size/8);
            if ((op.actions&ZYDIS_OPERAND_ACTION_READ) && (mask&~s.replaced)) {
                observe_entry(s,mask);
                if (!extended && !layout)
                    stack_scalars.address(static_cast<unsigned>((at-40)/8),op.size,!(at%8) && !(mask&s.replaced));
            }
            if (op.actions&ZYDIS_OPERAND_ACTION_WRITE) {
                if (op.size<64 && s.saved_count && saved_at(s,at-at%8)) return false;
                if (stored && *stored && at%8) return false;
                if (!write_saved(s,at,end,stored ? *stored : Spill{})) return false;
                s.replaced|=mask;
                written_slots|=1u<<((at-40)/8);
                scalar_slot_writes&=!(at%8) && op.size>=32 && !(stored && *stored);
            }
            return true;
        }
        if (at<8 || end>(unix_abi ? 8 : 40) || !op.size || op.size%8) {
            // A local cursor with an unknown limit may have stopped
            // before this iteration. Do not turn its extrapolated write
            // into a definite return-address overwrite. Stop the path.
            if (at<0 && end>0 && ip && arrivals.active->value.repeated_store==ip)
                return false;
            input_conflict=true;
            return false;
        }
        const auto bits=static_cast<U32>(((std::uint64_t{1}<<(end-at))-1)<<(at-8));
        const auto offset=static_cast<unsigned>(at-8);
        const auto slot=offset/8;
        const bool aligned_home=offset%8==0 && op.size<=64;
        if (op.actions&ZYDIS_OPERAND_ACTION_MASK_READ) {
            if ((s.home&bits)!=bits) {
                input_conflict=true;
                return false;
            }
            if (s.home_exposed&bits) {
                defer(s);
                // An escaped home no longer proves a use of the original
                // register. An anonymous body must establish that input
                // independently. Keep possible pointer aliases for stores
                // and returns without assigning any value to the reload.
                // A comparison of a declared dword's low bytes creates
                // no alias. It does not consume the original value.
                // The caller still has to establish a full setter.
                const bool test=layout && compare && scalar_access && !atomic && slot<layout->count &&
                    layout->bits[slot]==32 && op.size<=32 && ((s.home_exposed>>offset)&255)==15;
                if ((move || test || (!layout && scalar_access && !atomic && (op.size<=32 || compare))) &&
                    !shared_lifetime && !depth && aligned_home &&
                    (s.home_exposed&bits)==bits && op.actions==ZYDIS_OPERAND_ACTION_READ &&
                    (layout ? (test || op.size==32 || op.size==64) : scalar_access)) {
                    if (!layout) exposed_reads[slot]=std::max(exposed_reads[slot],std::uint8_t(op.size));
                    if (move && op.size==64)
                        move->possible_alias=static_cast<std::uint16_t>(layout ? 1u<<win[slot] : initial_args);
                } else input_conflict=true;
            }
            const auto carried=s.home_origins&bits;
            if (carried && move && !move->folded) {
                // An aligned reload is a transfer of entry bytes, like
                // a register copy. Keep other home aliases unresolved.
                if (!aligned_home) {
                    // A zero-extended field of a previously read integer
                    // consumes these entry bytes. Do not move the high
                    // byte's origin to the low byte of the destination.
                    if (!depth && !layout && !extended && move->zero_extend &&
                        !s.frame_escaped && !s.home_exposed && carried==bits &&
                        op.size<=16 && offset%8+op.size/8<=8 && (low_reads&(1u<<win[slot]))) {
                        const auto field=static_cast<unsigned char>(carried>>(slot*8));
                        return observe({static_cast<unsigned char>(win[slot]+1),field},field);
                    }
                    input_conflict=true;
                    return false;
                }
                move->reload={static_cast<unsigned char>(win[slot]+1),static_cast<unsigned char>(carried>>offset)};
            } else if (carried) {
                for (unsigned i=0;i<std::size(win);++i) {
                    const auto bytes=static_cast<unsigned char>(carried>>(i*8));
                    if (bytes && !observe({static_cast<unsigned char>(win[i]+1),bytes},bytes)) return false;
                }
            }
        }
        if (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
            // An ordinary, same-size replacement of a scalar leaves
            // its home fully initialized. This mask classifies the
            // address only. Never recover the overwritten value from
            // it or let a path bypassing the home store reuse it.
            const bool complete=!scalar_source && aligned_home && (op.size==32 || op.size==64) &&
                op.actions==ZYDIS_OPERAND_ACTION_WRITE && !(move && move->source.origin);
            if (!aligned_home) s.replaced_homes=0; // May overlap a neighbouring home.
            else if (complete && !atomic && op.size==32 &&
                (((s.home_origins|s.home_exposed)>>(8*slot))&255u)==255)
                s.replaced_homes|=1u<<slot;
            else s.replaced_homes&=~(1u<<slot);
            if (!complete || atomic || ((s.scalar_homes>>(slot*8))&255u)!=(bits>>offset))
                s.scalar_homes&=~bits;
            if (!complete) {
                // An existing scratch dword can be overwritten by a
                // float from a different ordinal. This is not a spill
                // of the entry register belonging to this address.
                const auto lane=scalar_source&255u;
                const bool replacement=!depth && !layout && !extended && !shared_lifetime && !atomic &&
                    op.actions==ZYDIS_OPERAND_ACTION_WRITE && aligned_home && op.size==32 &&
                    std::has_single_bit(lane) && lane<16 && lane!=(1u<<slot) && (s.home&bits)==bits &&
                    !((s.home_origins|s.home_exposed)&bits);
                if (!replacement) non_scratch_writes|=bits;
            }
        }
        if ((op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) && (s.home_origins&bits)) {
            input_conflict=true;
            return false;
        }
        if (op.actions&ZYDIS_OPERAND_ACTION_WRITE) {
            s.home|=bits;
            s.home_origins&=~bits;
            s.home_exposed&=~bits;
            if (aligned_home && scalar_source) {
                const auto low=op.size==32 ? 1u : 0x101u;
                if ((scalar_source&(low*255u))==(low<<slot)) s.scalar_homes|=bits;
            }
            // The conventional copy to an argument's own Win64 home
            // transports the value. The store alone cannot prove use.
            if (move && aligned_home && move->source.origin==win[slot]+1) {
                s.home_origins|=(U32(move->source.bytes)<<offset)&bits;
                move->homed=move->source.bytes!=0;
            }
        }
        return true;
    }

    bool flags(State &s,const Ins &ins) {
        const auto *f=ins.cpu_flags;
        if (!f) return true;
        if (f->tested&~s.flags) return false;
        if ((f->modified|f->set_1|f->undefined)&ZYDIS_CPUFLAG_DF) s.unknown_direction=true;
        else if (f->set_0&ZYDIS_CPUFLAG_DF) s.unknown_direction=false;
        s.flags=(s.flags&~f->undefined)|f->modified|f->set_0|f->set_1;
        return true;
    }

    bool variable_frame(const State &s) const {
        return !unix_abi && !depth && !layout && !extended && !leaf_only &&
               !possible_handler && !shared_lifetime && !cleanups &&
               s.stack[5]!=no_stack && !s.bounded(5) && s.stack[5]<=0 && s.stack[4]<0;
    }
    std::optional<int> new_stack(State &s,const Ins &ins,const Operand *ops,unsigned operand,InputValues &numbers) {
        const auto old=s.stack[4];
        const auto m=ins.mnemonic;
        if (!operand && ins.operand_count_visible==2 && variable_frame(s)) {
            if (m==ZYDIS_MNEMONIC_SUB && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                numbers.amount(gpr_number(ops[1].reg.value))) {
                s.bounds|=1u<<4;
                return old-numbers.begin_area();
            }
            if (m==ZYDIS_MNEMONIC_AND && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto align=0-ops[1].imm.value.u;
                if (align>=16 && align<=stack_limit && std::has_single_bit(align)) {
                    if (align>16) s.bounds|=1u<<4;
                    return old-((old+8)&15);
                }
            }
        }
        if (s.bounds) {
            if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA) {
                if (operand || ins.operand_count_visible!=2) return {};
                const auto id=m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                    gpr_number(ops[1].reg.value) : m==ZYDIS_MNEMONIC_LEA && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY ?
                    gpr_number(ops[1].mem.base) : -1;
                if (id<0 || s.bounded(id)) return {};
                s.bounds&=~(1u<<4);
            } else if (s.bounded(4) && m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB) return {};
        }
        if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) return old-8;
        if (m==ZYDIS_MNEMONIC_POP && ins.operand_width==64 && operand) return old+8;
        if (operand) return {};
        if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto frame=stack_base(s,ops[1].reg.value);
            if (frame!=no_stack) return frame;
        }
        if (m==ZYDIS_MNEMONIC_LEA && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            ops[1].mem.index==ZYDIS_REGISTER_NONE && ops[1].mem.disp.value>=-int(stack_limit) &&
            ops[1].mem.disp.value<=int(stack_limit)) {
            const auto frame=stack_base(s,ops[1].mem.base);
            if (frame!=no_stack) return frame+static_cast<int>(ops[1].mem.disp.value);
        }
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
            ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[1].imm.value.s>=-int(stack_limit) &&
            ops[1].imm.value.s<=int(stack_limit))
            return old+(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*static_cast<int>(ops[1].imm.value.s);
        return {};
    }

    bool masks_origins(const State &s,const Operand &input,std::uint64_t other) const {
        if (!other) return false;
        const auto id=gpr_number(input.reg.value);
        if (id<0 || !s.values[id].origin) return false;
        auto live=s.values[id].bytes&register_bytes(input.reg.value,input.size);
        int position=-int(InputValues::offset(input.reg.value));
        // Every overlapping originating byte must be irrelevant. A
        // partly masked byte still carries its original evidence.
        while (live) {
            if (live&1u) {
                if (position<0 || ((other>>position)&255u)!=255u) return false;
            }
            live>>=1;
            position+=8;
        }
        return true;
    }

    // REP STOS with a constant count often initializes a local array.
    // The destination advances by the full byte count. A generic
    // conditional RDI write would lose both the extent and the pointer.
    bool clear_local(State &s,const Ins &ins,InputValues &numbers) {
        if (s.bounded(7) || s.bounded(4) || s.unknown_direction || ins.address_width!=64 || numbers.repeat<0 ||
            !(ins.attributes&ZYDIS_ATTRIB_HAS_REP) || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return false;
        if (!numbers.repeat) return true;
        const auto width=ins.operand_width;
        const auto start=s.stack[7];
        if (start==no_stack || start<s.stack[4] || start>=0 || width<8 || width>64 ||
            (fixed_width::low(width)&~numbers.registers[0].zero) || numbers.repeat>-start/(width/8)) return false;
        const auto end=start+numbers.repeat*(width/8);
        if (!write_saved(s,start,end,{})) return false;
        if (end>s.stack[4]+32 && start<s.stack[4]+32+stack_span) s.outgoing=0;
        s.stack[7]=end;
        s.stack[1]=no_stack;
        s.values[1]=s.values[7]={};
        s.facts.retain(~((1u<<1)|(1u<<7)));
        s.aliases[1]=s.aliases[7]=s.call_results[1]=s.call_results[7]=0;
        constexpr unsigned changed=(1u<<1)|(1u<<7);
        s.retain_members(~changed);
        s.preserved&=~changed;
        s.copies&=~changed;
        untouched&=~changed;
        s.narrow_values=(s.narrow_values&~changed)|(1u<<1);
        numbers.registers[7]={};
        numbers.registers[1]={.zero=UINT64_MAX};
        numbers.repeat=0;
        return true;
    }

    // A fixed-size string copy from a private local to a caller
    // destination is a real output write. Account for the complete
    // region before retiring RCX, RSI and RDI. A conditional or
    // unbounded copy cannot establish a hidden result convention.
    bool copy_local(State &s,const Ins &ins,InputValues &numbers) {
        if (ins.address_width!=64 || s.unknown_direction || s.bounded(4) ||
            s.bounded(6) || s.bounded(7) || numbers.repeat<0 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK))) return false;
        if (!numbers.repeat) return true;
        const auto unit=int(ins.operand_width/8);
        const auto start=s.stack[6];
        if (unit<1 || unit>8 || start==no_stack || start<s.stack[4] || start>=0 ||
            numbers.repeat>-start/unit || s.stack[7]!=no_stack) return false;
        const auto end=start+numbers.repeat*unit;
        if (s.scratch && start<scratch_at+8 && end>scratch_at) return false;
        const auto output=pointer_origins(s,7);
        if (!std::has_single_bit(output) || !s.values[7].origin || s.values[7].bytes!=255 ||
            output!=(1u<<(s.values[7].origin-1))) return false;
        // The implicit address operand is a real consumer, even
        // when RDI was saved before a call and the result is scalar.
        if (!observe(s.values[7],255)) return false;
        if (s.frame_escaped) expose_home(s);
        s.stored|=output;
        direct_stores|=output;
        stored_inputs|=output;
        s.separate&=~output;
        frame_only=first_cell_only=false;
        s.stack[6]=end;
        s.stack[1]=no_stack;
        constexpr unsigned changed=(1u<<1)|(1u<<6)|(1u<<7);
        s.retain_members(~changed);
        for (const auto i:{1,6,7}) {
            s.values[i]={};
            s.aliases[i]=s.call_results[i]=0;
            numbers.registers[i]={};
        }
        // RDI advances, so a subsequent copy from it no longer
        // returns the original pointer.
        s.facts.retain(~changed);
        s.preserved&=~changed;
        s.copies&=~changed;
        untouched&=~changed;
        s.narrow_values=(s.narrow_values&~changed)|(1u<<1);
        numbers.registers[1]={.zero=UINT64_MAX};
        numbers.reloaded&=~changed;
        numbers.repeat=0;
        return true;
    }

    enum class UpperUse { Live, Dead, ReturnOnly, Unknown };

    // Stale bytes above bit 7 cannot affect parity or auxiliary carry.
    // ADD and SUB can also expose them through overflow and carry. Only
    // definite flag writes count: INC preserves CF, a shift can be zero.
    bool replaces_result_flags(unsigned off,bool arithmetic=false) const {
        unsigned affected=ZYDIS_CPUFLAG_ZF|ZYDIS_CPUFLAG_SF,steps=6;
        if (arithmetic) affected|=ZYDIS_CPUFLAG_OF|ZYDIS_CPUFLAG_CF;
        return suffix(off,steps,[&](const MicroOp &op,const auto &flow) {
            const auto &ins=*op.ins;
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return Route::Reject;
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_JMP:
                return !leaf_only && flow.flow==Flow::Jump ? Route::Taken : Route::Reject;
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_NOP:
            case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
                return Route::Fall;
            case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_CMP:
            case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_XOR:
            case ZYDIS_MNEMONIC_TEST: break;
            default: return Route::Reject;
            }
            const auto f=op.flags();
            if (f.read&affected) return Route::Reject;
            affected&=~(f.replaced&~f.undefined);
            return affected ? Route::Fall : Route::Done;
        });
    }

    // MOVD/MOVQ zero the rest of the XMM destination. Track just the
    // required input bytes through consecutive in-place shuffles. No
    // other consumer can observe a discarded byte inside this sequence.
    unsigned shuffled_width(unsigned off,Reg dst,unsigned width) const {
        std::array<unsigned char,16> lanes{};
        for (unsigned i=0;i<width/8;++i) lanes[i]=static_cast<unsigned char>(8*(i+1));
        unsigned used=width,steps=4;
        suffix(off,steps,[&](const MicroOp &op,const auto &) {
            const auto &ins=*op.ins;
            const auto *v=op.operands.data();
            if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX ||
                ins.operand_count_visible<2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                v[0].reg.value!=dst || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].reg.value!=dst ||
                !(v[0].actions&ZYDIS_OPERAND_ACTION_WRITE)) return Route::Reject;
            const auto old=lanes;
            unsigned unit=0;
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_PUNPCKLBW: case ZYDIS_MNEMONIC_VPUNPCKLBW: unit=1; break;
            case ZYDIS_MNEMONIC_PUNPCKLWD: case ZYDIS_MNEMONIC_VPUNPCKLWD: unit=2; break;
            case ZYDIS_MNEMONIC_PUNPCKLDQ: case ZYDIS_MNEMONIC_VPUNPCKLDQ: unit=4; break;
            case ZYDIS_MNEMONIC_PSHUFD: case ZYDIS_MNEMONIC_VPSHUFD:
                if (ins.operand_count_visible!=3 || v[2].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return Route::Reject;
                for (unsigned i=0;i<16;++i)
                    lanes[i]=old[4*((v[2].imm.value.u>>(2*(i/4)))&3u)+i%4];
                break;
            case ZYDIS_MNEMONIC_VPBROADCASTB: used=old[0]; return Route::Done;
            case ZYDIS_MNEMONIC_VPBROADCASTW: used=std::max(old[0],old[1]); return Route::Done;
            default: return Route::Reject;
            }
            if (unit) {
                if (ins.operand_count_visible==3 &&
                    (v[2].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[2].reg.value!=dst)) return Route::Reject;
                for (unsigned i=0;i<16;++i) lanes[i]=old[(i/(2*unit))*unit+i%unit];
            }
            used=*std::max_element(lanes.begin(),lanes.end());
            return used ? Route::Fall : Route::Done;
        });
        return used;
    }

    // Logical operations and CMOV preserve byte positions. Follow
    // residual entry bytes until both their data and flag uses die.
    // A low-byte store can coexist with a full-width conditional move.
    UpperUse upper_use(unsigned off,int dst,unsigned live) const {
        constexpr unsigned affected=ZYDIS_CPUFLAG_ZF|ZYDIS_CPUFLAG_SF;
        unsigned flags=affected,regs=1u<<dst;
        const auto bit=[](Reg reg) {
            const auto id=gpr_number(reg);
            return id<0 ? 0u : 1u<<id;
        };
        unsigned steps=10;
        UpperUse result=UpperUse::Unknown;
        const auto done=[&](UpperUse use){result=use;return Route::Done;};
        std::uint64_t lanes=0;
        for (auto b=live;b;b&=b-1) lanes|=UINT64_C(255)<<(8*std::countr_zero(b));
        suffix(off,steps,[&](const MicroOp &op,const auto &) {
            const auto &ins=*op.ins;
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return Route::Reject;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                !flags && (regs&1u) && !(regs&(nonvolatile|(1u<<4)))) return done(UpperUse::ReturnOnly);
            const auto f=op.flags();
            if (ins.operand_count_visible!=2 || !visible_data(ins) || (flags&f.read)) return Route::Reject;
            flags&=~(f.replaced&~f.undefined);
            // A narrow copy may already have dropped the last residual
            // byte. Once its flags die, this operation needs no data rule.
            if (!regs && !flags) return done(UpperUse::Dead);
            const auto &to=op.operands[0],&from=op.operands[1];
            const auto m=ins.mnemonic;
            const auto dest=to.type==ZYDIS_OPERAND_TYPE_REGISTER ? bit(to.reg.value) : 0u;
            if (ins.meta.category==ZYDIS_CATEGORY_CMOV && dest && from.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                bit(from.reg.value)) {
                // Either value can survive. Never clear the old destination.
                if (regs&bit(from.reg.value)) regs|=dest;
            } else if (m==ZYDIS_MNEMONIC_MOV && dest && to.size>=32 &&
                       from.type==ZYDIS_OPERAND_TYPE_REGISTER && bit(from.reg.value)) {
                // An ordinary copy can postpone the first actual use.
                // A dword assignment also clears the high half.
                const bool carries=(regs&bit(from.reg.value)) && (live&register_bytes(from.reg.value,from.size));
                regs=(regs&~dest)|(carries ? dest : 0u);
            } else if (dest && from.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                       (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)) {
                if ((regs&dest) && (live&register_bytes(to.reg.value,to.size))) flags|=affected;
            } else if (m==ZYDIS_MNEMONIC_ADD && dest && to.reg.value==ZYDIS_REGISTER_RSP &&
                       from.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (regs&dest) return Route::Reject;
            } else {
                if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
                    m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) return Route::Reject;
                for (const auto &v:op.operands.first(2))
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && !bit(v.reg.value)) return done(UpperUse::Live);
                for (auto r=regs;r;r&=r-1)
                    if (op.gpr(std::countr_zero(r)).read&lanes) return done(UpperUse::Live);
                if ((to.actions&ZYDIS_OPERAND_ACTION_WRITE) && to.size>=32) regs&=~dest;
            }
            return !regs && !flags ? done(UpperUse::Dead) : Route::Fall;
        });
        return result;
    }

    // Some Win64 prologues reserve eight bytes by pushing an arbitrary
    // volatile register. Verify the allocation and the preceding saves,
    // then track the surviving entry bytes until they are overwritten.
    bool pushed_allocation(State &s) {
        if (s.bounded(4)) return false;
        if (leaf_only || unix_abi || s.frame_escaped || s.scratch || s.off>bytes.size()) return false;
        if (!verified_push_allocation(image,base,base+extent,base+s.off,s.stack[4])) return false;
        scratch_at=s.stack[4]-8;
        s.scratch=255;
        return true;
    }

    // Account for implicit loads and for all aliases of the slot.
    // A discarded POP is safe only immediately before returning.
    bool scratch_use(State &s,const Ins &ins,const Operand *ops) const {
        const auto m=ins.mnemonic;
        if (ins.meta.category==ZYDIS_CATEGORY_RET || address_hint(ins)) return true;
        if (m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_width!=64 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            if (s.stack[4]>=scratch_at+8) return true;
            const auto id=gpr_number(ops[0].reg.value);
            return s.stack[4]==scratch_at && id>0 && id!=4 && !(nonvolatile&(1u<<id)) &&
                s.off<bytes.size() && bytes[s.off]==0xc3;
        }
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_LEAVE) return false;
        // Transfer still rejects the scratch slot. Only a verified
        // page probe can return with it intact.
        if (ins.meta.category==ZYDIS_CATEGORY_CALL)
            return variable_frame(s) && ops[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        if (ins.operand_count_visible==2 && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (m==ZYDIS_MNEMONIC_MOV && ops[0].reg.value==ZYDIS_REGISTER_RBP &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].reg.value==ZYDIS_REGISTER_RSP) return true;
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].mem.index==ZYDIS_REGISTER_NONE) {
                if (ops[0].reg.value==ZYDIS_REGISTER_RBP && ops[1].mem.base==ZYDIS_REGISTER_RSP &&
                    !ops[1].mem.disp.value) return true;
                if (ops[0].reg.value==ZYDIS_REGISTER_RSP && ops[1].mem.base==ZYDIS_REGISTER_RBP &&
                    !s.bounded(5) && s.stack[5]==scratch_at && ops[1].mem.disp.value==8) return true;
            }
            if (ops[0].reg.value==ZYDIS_REGISTER_RSP && m==ZYDIS_MNEMONIC_SUB &&
                ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && variable_frame(s)) return true;
            if (s.bounds && ops[0].size==64 && s.bounded(gpr_number(ops[0].reg.value)) &&
                ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
                 (m==ZYDIS_MNEMONIC_AND && std::has_single_bit(0-ops[1].imm.value.u) &&
                  0-ops[1].imm.value.u<=stack_limit))) return true;
            if (s.bounds && ops[0].size==64 && gpr_number(ops[0].reg.value)>=0 &&
                m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                s.bounded(gpr_number(ops[1].reg.value))) return true;
            if (m==ZYDIS_MNEMONIC_ADD && ops[0].reg.value==ZYDIS_REGISTER_RSP &&
                ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[1].imm.value.u==8) return true;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=ops[i];
            if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && stack_base(s,op.reg.value)!=no_stack &&
                ((op.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || op.size<32 ||
                 (op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))) return false;
            if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            if (stack_base(s,op.mem.index)!=no_stack) return false;
            const auto base_at=stack_base(s,op.mem.base);
            if (base_at==no_stack) continue;
            // Bounded operands get a full interval check in memory().
            if (s.bounded(gpr_number(op.mem.base)) && m!=ZYDIS_MNEMONIC_BT &&
                m!=ZYDIS_MNEMONIC_BTS && m!=ZYDIS_MNEMONIC_BTC && m!=ZYDIS_MNEMONIC_BTR) continue;
            if (op.mem.index!=ZYDIS_REGISTER_NONE || m==ZYDIS_MNEMONIC_LEA ||
                m==ZYDIS_MNEMONIC_BT || m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BTC ||
                m==ZYDIS_MNEMONIC_BTR || !op.size || op.size%8) return false;
            const auto start=base_at+op.mem.disp.value-scratch_at;
            if (start>=8 || start+op.size/8<=0) continue;
            if (start<0 || start+op.size/8>8) return false;
            const auto mask=((1u<<(op.size/8))-1u)<<start;
            if (!(mask&s.scratch)) continue;
            if (i || op.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                (m!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,ops))) return false;
            s.scratch=static_cast<unsigned char>(s.scratch&~mask);
        }
        return true;
    }

    // In an escaped frame a selected pointer can itself point back
    // into the frame. Use only the fact that the frame may be passed:
    // no use of this register until a direct call consumes or kills it.
    bool forwards_buffer(unsigned at,int reg) const {
        if (!(initial_args&(1u<<reg))) return false;
        for (unsigned i=0;i<8 && at<bytes.size();++i) {
            const auto instruction=at_offset(at);
            if (!instruction) return false;
            const auto &ins=*instruction.ins;
            const auto *ops=instruction.operands.data();
            at+=ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                // A stack allocation helper has a different clobber set.
                const auto next=at_offset(at);
                return ins.raw.imm[0].is_relative && next && !allocation_sub(next);
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (ins.operand_count_visible!=2 || (ins.mnemonic!=ZYDIS_MNEMONIC_MOV &&
                ins.mnemonic!=ZYDIS_MNEMONIC_LEA && ins.meta.category!=ZYDIS_CATEGORY_CMOV) ||
                ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(ops[0].reg.value)==4)
                return false;
            for (unsigned n=0;n<2;++n) {
                const auto &op=ops[n];
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(op.reg.value)==reg) return false;
                if (op.type==ZYDIS_OPERAND_TYPE_MEMORY && (gpr_number(op.mem.base)==reg ||
                    gpr_number(op.mem.index)==reg)) return false;
            }
        }
        return false;
    }

    bool select_buffer(const State &s,const Operand &from,int dst) {
        if (s.bounds) return false;
        const auto src=from.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(from.reg.value) : -1;
        if (typed_vectors && s.stack[dst]>=8 && src>=0 && s.stack[src]>=8) {
            // A floating clamp may select one of two scalar temporaries.
            // Check both addresses independently, including the width
            // and all later uses of the selected pointer on each arm.
            const auto local=[&](int reg) {
                if (reg==4 || s.values[reg].origin || s.call_results[reg] || s.aliases[reg]) return false;
                const int at=s.stack[reg];
                if (at<8 || at>=40 || at%8 || saved_at(s,at)) return false;
                const auto cell=(s.home>>(at-8))&255u;
                const auto invalid=s.home_origins|s.home_exposed|non_scratch_writes;
                return (cell==15 || cell==255) && !(invalid&(255u<<(at-8)));
            };
            if (depth || unix_abi || layout || extended || shared_lifetime || leaf_only ||
                !local(dst) || !local(src)) {
                input_conflict=true;
                return false;
            }
            State taken=s;
            taken.stack[dst]=s.stack[src];
            if (alternative(taken)) return true;
            input_conflict=true;
            return false;
        }
        // A private buffer may be selected against an ordinary pointer.
        // Preserve the private coordinate on one path only. Do not turn
        // a saved entry pointer or an earlier call result into a fresh
        // pointer, and do not combine two different frame coordinates.
        if (depth || unix_abi || layout || extended || shared_lifetime || leaf_only ||
            dst==4 || s.stack[dst]<s.stack[4] || s.stack[dst]>=0 ||
            s.values[dst].origin || s.call_results[dst] || s.aliases[dst]) return false;
        if (from.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (src<0 || s.values[src].origin || s.call_results[src] ||
                s.aliases[src] || s.stack[src]!=no_stack) return false;
        } else if (from.type==ZYDIS_OPERAND_TYPE_MEMORY && from.mem.index==ZYDIS_REGISTER_NONE) {
            const auto frame=stack_base(s,from.mem.base);
            const auto at=std::int64_t(frame)+from.mem.disp.value;
            if (frame==no_stack || at<s.stack[4] || at+8>0 || at%8) return false;
            if (s.saved_count)
                for (const auto &slot:s.saved)
                    if (slot && slot.at<at+8 && at<slot.at+8) return false;
        } else return false;
        if (s.frame_escaped) return forwards_buffer(s.off,dst);
        State taken=s;
        taken.stack[dst]=no_stack;
        return alternative(taken);
    }

    // XCHG is often the one-byte spelling of a transfer through RAX.
    // Neither old register is consumed merely because it moves. Move
    // both byte origins together and wait for the real use on that path.
    bool exchange(State &s,const Operand *ops,InputValues &numbers) {
        const int a=gpr_number(ops[0].reg.value),b=gpr_number(ops[1].reg.value);
        if (a<0 || b<0 || a==4 || b==4) return false;
        const auto pair=(1u<<a)|(1u<<b);
        const bool wide=ops[0].size==64;
        for (int id:{a,b}) {
            if (s.preserved&(1u<<id)) s.values[id]={static_cast<unsigned char>(id+1),255};
            if (!wide) {
                if (s.stack[id]!=no_stack) return false;
                s.values[id].bytes&=15;
                s.call_results[id]=s.aliases[id]=0;
                numbers.registers[id]={.zero=numbers.registers[id].zero|UINT64_C(0xffffffff00000000)};
            }
        }
        if (pair&1u) {
            changed_rax=true;
            s.swap_exit=a!=b && s.values[0].origin!=1 && s.values[a+b].origin==a+b+1 &&
                (initial_args&(1u<<(a+b)));
            s.field_result=0;
        }
        if (pair&2u) numbers.repeat=-1;
        s.preserved&=~pair;
        untouched&=~pair;
        numbers.reloaded&=~pair;
        std::swap(s.values[a],s.values[b]);
        std::swap(numbers.registers[a],numbers.registers[b]);
        if (wide) {
            std::swap(s.stack[a],s.stack[b]);
            std::swap(s.aliases[a],s.aliases[b]);
            std::swap(s.call_results[a],s.call_results[b]);
            const auto exchange_bits=[&](auto &bits) {
                if (((bits>>a)^(bits>>b))&1u) bits^=pair;
            };
            exchange_bits(s.bounds);
            exchange_bits(s.copies);
            exchange_bits(s.narrow_values);
            exchange_bits(s.member);
            exchange_bits(s.address);
            exchange_bits(s.facts.zero);
            exchange_bits(s.facts.nonzero);
            exchange_bits(s.facts.whole);
            exchange_bits(s.facts.literal);
        } else {
            s.copies&=~pair;
            s.retain_members(~pair);
            s.narrow_values|=pair;
            s.facts.retain(~pair);
        }
        return true;
    }
    static unsigned extra_spill(const Ins &ins,const Operand *v) {
        if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            v[0].mem.base!=ZYDIS_REGISTER_RSP || v[0].mem.index!=ZYDIS_REGISTER_NONE ||
            v[0].actions!=ZYDIS_OPERAND_ACTION_WRITE || ins.address_width!=64 ||
            v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].actions!=ZYDIS_OPERAND_ACTION_READ ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_LOCK))) return 0;
        const auto x=xmm_id(v[1].reg.value);
        if ((x!=4 && x!=5) || v[0].mem.disp.value!=8+x*8) return 0;
        const auto m=ins.mnemonic;
        if (v[0].size==32 && (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS)) return 1u<<(x-4);
        if (v[0].size==64 && (m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD)) return 1u<<(x-4);
        return 0;
    }
    // A subsequent overwrite of exactly the bytes already read at a
    // position is a separate physical effect. Keep it visible alongside
    // the integer arguments. No escaping address, reload, intervening
    // path or other vector use can be covered by this proof.
    bool verify_reuse(const CallInputs &result) {
        if (!reused_slot_vectors || !result.resolved || result.count!=4 || result.unresolved ||
            result.trial || result.vectors || result.encoded || result.stack_floating ||
            result.required || stack_argument_address || incomplete || uncertain_flow || !normal_exit ||
            input_conflict || inconsistent_decode || exhausted || bytes.size()!=extent) return false;
        unsigned consumed=0,stores=0;
        return suffix(0,budget.instructions,[&](const MicroOp &operation,const auto &flow) {
            const auto &ins=*operation.ins;
            const auto *v=operation.operands.data();
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET)
                return flow.ip+flow.length==base+extent && ins.length==1 && stores==reused_slot_vectors ?
                    Route::Done : Route::Reject;
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || ins.address_width!=64 ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_LOCK))) return Route::Reject;
            const auto spill=extra_spill(ins,v);
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &op=v[i];
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    if (gpr_number(op.reg.value)==4 || (xmm_id(op.reg.value)>=0 && !spill)) return Route::Reject;
                } else if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto &mem=op.mem;
                    if (mem.index==ZYDIS_REGISTER_RSP || mem.type!=ZYDIS_MEMOP_TYPE_MEM) return Route::Reject;
                    if (mem.base!=ZYDIS_REGISTER_RSP) {
                        if (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return Route::Reject;
                        continue;
                    }
                    if (mem.index!=ZYDIS_REGISTER_NONE || mem.disp.value<40 || mem.disp.value%8 ||
                        mem.disp.value>=40+stack_span) return Route::Reject;
                    const auto slot=static_cast<unsigned>((mem.disp.value-40)/8);
                    if (result.stack[slot]!=op.size) return Route::Reject;
                    const auto bit=1u<<slot;
                    if (stores&bit) return Route::Reject;
                    if (spill) {
                        if (spill!=bit || !(consumed&bit)) return Route::Reject;
                        stores|=bit;
                    } else {
                        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.actions!=ZYDIS_OPERAND_ACTION_READ ||
                            i!=1 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(v[0].reg.value)<0)
                            return Route::Reject;
                        consumed|=bit;
                    }
                }
            }
            return Route::Fall;
        });
    }
    bool update(State &s,const Ins &ins,const Operand *ops,InputValues &numbers) {
        const auto m=ins.mnemonic;
        if (!flags(s,ins)) return false;
        if (m==ZYDIS_MNEMONIC_XCHG && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[0].size==ops[1].size && (ops[0].size==64 || ops[0].size==32))
            return exchange(s,ops,numbers);
        if (!unix_abi && ins.meta.category==ZYDIS_CATEGORY_STRINGOP && (ins.attributes&ZYDIS_ATTRIB_HAS_REP) &&
            (m==ZYDIS_MNEMONIC_MOVSB || m==ZYDIS_MNEMONIC_MOVSW ||
             m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_MOVSQ) &&
            s.stack[6]!=no_stack && s.stack[7]==no_stack) {
            return copy_local(s,ins,numbers);
        }
        if (!unix_abi && s.stack[7]!=no_stack && (ins.attributes&ZYDIS_ATTRIB_HAS_REP) &&
            (m==ZYDIS_MNEMONIC_STOSQ || m==ZYDIS_MNEMONIC_STOSD ||
             m==ZYDIS_MNEMONIC_STOSW || m==ZYDIS_MNEMONIC_STOSB)) {
            return clear_local(s,ins,numbers);
        }
        if (restores_vector_state(m)) return false;
        if (m==ZYDIS_MNEMONIC_VZEROUPPER) return true;
        if (s.extra_xmm && win64_extended_xmm_read(ins,ops,s.extra_xmm)) {
            const auto spill=extra_spill(ins,ops);
            if (!spill || depth || extended || layout || shared_lifetime || s.frame_escaped ||
                s.stack[4]!=0 || s.bounded(4)) {
                unsupported_vectors=input_conflict=true;
                return false;
            }
            reused_slot_vectors|=static_cast<std::uint8_t>(spill);
        }
        if (m==ZYDIS_MNEMONIC_VZEROALL) {
            untouched_xmm=0;
            s.vector=0;
            s.xmm_origins={};
            return true;
        }
        if (m==ZYDIS_MNEMONIC_LEAVE) {
            if (ins.operand_width!=64 || s.stack[5]==no_stack || s.stack[5]>-8 || s.bounded(5)) return false;
            s.bounds&=~(1u<<4);
            s.outgoing=0;
            s.stack[4]=s.stack[5]+8;
            s.facts.retain(~((1u<<4)|(1u<<5)));
            numbers.registers[4]=numbers.registers[5]={};
            numbers.changed_sp();
            s.stack[5]=no_stack;
            s.values[5]={};
            s.retain_members(~(1u<<5));
            s.aliases[5]=0;
            s.call_results[5]=0;
            s.copies&=~(1u<<5);
            s.narrow_values&=~(1u<<5);
            return true;
        }

        const bool clear=zero(ins,ops);
        const bool mask_constant=(s.vector || has_lane_copies) && xmm_constant_mask(ins,ops);
        // SBB r,r consumes CF, checked by flags() above. It does not
        // consume the old register or necessarily produce zero.
        const bool borrow=m==ZYDIS_MNEMONIC_SBB && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[0].reg.value==ops[1].reg.value;
        // AND and TEST determine both their data result and their flags
        // from the same bits. Memory addresses are still read normally.
        const bool mask_reads=ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.operand_count_visible==2 &&
            (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_TEST);
        const int dst=ins.operand_count_visible && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
            gpr_number(ops[0].reg.value) : -1;
        int copy_src=-1;
        if (dst>=0 && ins.operand_count_visible>=2 && ops[0].size>=32) {
            if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
                copy_src=gpr_number(ops[1].reg.value);
            if (m==ZYDIS_MNEMONIC_LEA && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                ops[1].mem.index==ZYDIS_REGISTER_NONE && !ops[1].mem.disp.value)
                copy_src=gpr_number(ops[1].mem.base);
        }
        const bool copy=copy_src>=0;
        int indexed_address=no_stack;
        Spill restored;
        if (dst>=0 && ops[0].size==64) {
            if (m==ZYDIS_MNEMONIC_POP) restored=saved_at(s,s.stack[4]);
            if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                ops[1].mem.index==ZYDIS_REGISTER_NONE) {
                const auto frame=stack_base(s,ops[1].mem.base);
                const auto offset=ops[1].mem.disp.value;
                if (frame!=no_stack && !s.bounded(gpr_number(ops[1].mem.base)) &&
                    offset>=-int(stack_limit) && offset<=int(stack_limit))
                    restored=saved_at(s,frame+static_cast<int>(offset));
            }
        }
        const auto spill=[&](Reg r) {
            const auto id=gpr_number(r);
            // A spill must not promote a possible call result into a
            // proven pointer alias when the value is loaded again.
            Spill value;
            value.inputs=static_cast<std::uint16_t>(pointer_origins(s,id));
            if (id>=0 && (s.call_results[id]&initial_args)) value.result=s.call_results[id];
            return value;
        };
        const auto saved=m==ZYDIS_MNEMONIC_MOV && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[0].size==64 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER ? spill(ops[1].reg.value) : Spill{};
        if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) {
            const auto origins=ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                spill(ops[0].reg.value) : Spill{};
            if (!unix_abi && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && stack_base(s,ops[0].reg.value)!=no_stack)
                s.frame_escaped=true;
            if (!write_saved(s,s.stack[4]-8,s.stack[4],origins)) return false;
        }
        const bool move_to_home=!unix_abi && m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        HomeMove home_move;
        if (move_to_home) {
            const auto address=stack_base(s,ops[1].reg.value);
            if (address!=no_stack) {
                // A stored frame pointer can reappear in an untracked alias.
                s.frame_escaped=true;
                if (address>=8) {
                    defer(s);
                    input_conflict=true;
                    expose_home(s);
                }
            }
            const auto reg=gpr_number(ops[1].reg.value);
            const auto bytes=register_bytes(ops[1].reg.value,ops[1].size);
            if (reg>=0 && bytes!=2) {
                home_move.source=s.values[reg];
                home_move.source.bytes&=bytes;
            }
        }
        const auto copy_alias=copy ? s.aliases[copy_src] : 0;
        Value residual;
        const bool load_from_memory=!unix_abi && ins.operand_count_visible==2 && dst>=0 &&
            (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX) && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
        home_move.zero_extend=load_from_memory && m==ZYDIS_MNEMONIC_MOVZX;
        unsigned vector_kill=0,carried_lanes=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=ops[i];
            if ((copy || home_move.homed) && i==1) continue;
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (i>=ins.operand_count_visible && (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP))
                    continue;
                const unsigned width=m==ZYDIS_MNEMONIC_LEA ? std::min(ops[0].size,static_cast<ZyanU16>(ins.address_width)) :
                    ins.address_width;
                auto *home=(i==0 && move_to_home) || (i==1 && load_from_memory) ? &home_move : nullptr;
                // Include folded integer loads, never read-modify-write
                // destinations or bit strings with an implicit byte offset.
                const bool indexed=op.mem.index!=ZYDIS_REGISTER_NONE;
                const bool frame_base=op.mem.base==ZYDIS_REGISTER_RSP || op.mem.base==ZYDIS_REGISTER_RBP;
                const bool multiply=m==ZYDIS_MNEMONIC_IMUL && i==1 &&
                    (ins.operand_count_visible==2 || (ins.operand_count_visible==3 &&
                     ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE));
                const bool scalar=!unix_abi && (frame_base || indexed) &&
                    (ins.operand_count_visible==2 || multiply) && i<2 && ins.address_width==64 &&
                    (m==ZYDIS_MNEMONIC_MOV || (op.actions==ZYDIS_OPERAND_ACTION_READ &&
                     (m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD ||
                      m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_ADD ||
                      m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR ||
                      m==ZYDIS_MNEMONIC_XOR || multiply ||
                      (scalar_stack() && !indexed && i==1 && ins.meta.category==ZYDIS_CATEGORY_CMOV)))) &&
                    (ops[1-i].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                     (ops[1-i].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(ops[1-i].reg.value)>=0));
                // A nested helper has a distinct outgoing frame and
                // no caller-side validation for a wider scalar trial.
                const bool plain_slot=!unix_abi && !depth && !indexed && frame_base && width==64 &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK);
                if (s.home_exposed && plain_slot && !layout && !extended && i==1 && op.size==64 &&
                    dst>=0 && s.stack[dst]==no_stack && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
                     m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND)) {
                    // A folded qword read of an exposed home can alias
                    // an argument, but never reloads the original bytes.
                    // Private bytes remain ordinary arithmetic inputs.
                    home_move.folded=true;
                    home=&home_move;
                }
                const bool fixed_read=plain_slot && op.actions==ZYDIS_OPERAND_ACTION_READ &&
                    ((!i && ins.operand_count_visible==1 && (m==ZYDIS_MNEMONIC_DIV ||
                        m==ZYDIS_MNEMONIC_IDIV || m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL)) ||
                     (i==1 && ins.operand_count_visible==2 && (m==ZYDIS_MNEMONIC_BSF ||
                        m==ZYDIS_MNEMONIC_BSR || m==ZYDIS_MNEMONIC_TZCNT || m==ZYDIS_MNEMONIC_LZCNT ||
                        m==ZYDIS_MNEMONIC_POPCNT || (op.size<=64 && xmm_load_copy(ins,ops)))));
                const bool lane=plain_slot && !layout && !extended && integer_lane(ins,ops,i);
                Reg block=ZYDIS_REGISTER_NONE;
                if (plain_slot && i<2 && op.size>=128 && op.size<=512 && !(op.size%64) &&
                    ins.operand_count_visible==2 && ops[1-i].size==op.size && xmm_full_copy(ins) &&
                    (i ? xmm_load_copy(ins,ops) : xmm_store_copy(ins,ops))) block=ops[1-i].reg.value;
                const bool scalar_stack_read=!unix_abi && depth<=1 && !layout &&
                    frame_base && width==64 && (op.size==32 || op.size==64) &&
                    op.actions==ZYDIS_OPERAND_ACTION_READ && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX &&
                    i && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (i+1==ins.operand_count_visible || (i+2==ins.operand_count_visible &&
                        ops[i+1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) &&
                    (xmm_numeric_source_bits(ins)==op.size ||
                     (i+1==ins.operand_count_visible && xmm_id(ops[0].reg.value)>=0 && xmm_scalar_result_bits(ins)));
                // A two-address arithmetic update consumes the old
                // bytes before replacing them. Never use this path as
                // a definition of an outgoing argument to a child.
                const bool scalar_store=!i && frame_base && !layout && !depth &&
                    (op.size==32 || op.size==64) && op.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                    (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD ||
                     m==ZYDIS_MNEMONIC_VMOVSS || m==ZYDIS_MNEMONIC_VMOVSD) && xmm_store_copy(ins,ops);
                const bool update=!i && scalar_stack() &&
                    op.actions==(ZYDIS_OPERAND_ACTION_READ|ZYDIS_OPERAND_ACTION_WRITE) &&
                    (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND ||
                     m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_INC ||
                     m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT);
                U32 scalar_source=0;
                if (scalar_store && !unix_abi && width==64 && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX) {
                    const auto id=xmm_id(ops[1].reg.value);
                    if (id>=0 && id<16) scalar_source=s.xmm_origins[id]|(s.vector&vector_parts(ins,ops,1,false));
                }
                // A variable index can reach local storage only when
                // the entire interval is below the entry stack pointer.
                // It never contributes an outgoing or incoming slot.
                const bool indexed_local=indexed && !layout && !extended && !depth && !unix_abi &&
                    frame_base && width==64 && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) &&
                    (update || scalar_store || scalar_stack_read || (i==1 && op.actions==ZYDIS_OPERAND_ACTION_READ &&
                     op.size<=64 && xmm_load_copy(ins,ops)));
                const auto index=indexed && (scalar || indexed_local) ? gpr_number(op.mem.index) : -1;
                if (indexed && s.bounds && s.bounded(gpr_number(op.mem.base)) && width==64 &&
                    stack_base(s,op.mem.index)==no_stack &&
                    (i || !saved) && !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) &&
                    (m==ZYDIS_MNEMONIC_LEA || scalar || indexed_local)) {
                    if (const auto upper=numbers.upper(stack_base(s,op.mem.base),op)) {
                        if (!read(s,op.mem.base,width) || !read(s,op.mem.index,width)) return false;
                        if (m==ZYDIS_MNEMONIC_LEA) indexed_address=*upper;
                        else {
                            const auto end=*upper+op.size/8;
                            if (!op.size || op.size%8 || end>0 || (s.scratch && end>scratch_at)) return false;
                            for (const auto &slot:std::span(s.saved).first(s.saved_count)) if (slot.at<end) return false;
                            if (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) s.outgoing=0;
                        }
                        continue;
                    }
                }
                // An absorbing immediate still updates flags, but does
                // not use any entry bytes. Change only the projection
                // handed to the memory data-flow walk.
                const auto fixed=!i && fixed_memory_assignment(ins,ops);
                Operand written;
                if (fixed) {
                    written=op;
                    written.actions=ZYDIS_OPERAND_ACTION_WRITE;
                }
                if (!memory(s,base+s.off-ins.length,fixed ? written : op,width,m==ZYDIS_MNEMONIC_LEA,!i ? &saved : nullptr,home,
                            (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)!=0,
                            scalar || scalar_store || (!depth && (scalar_stack_read || fixed)) || fixed_read || lane || indexed_local,
                            index<0 ? UINT64_MAX : ~numbers.registers[index].zero,update || scalar_store,
                            m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST,block,scalar_source,
                            scalar_stack_read && !indexed)) return false;
            } else if (!clear && !borrow && !mask_constant && op.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       (op.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !full_mask(ins,ops)) {
                const auto reg=gpr_number(op.reg.value);
                // A register bit index wraps in the width of its destination.
                // A memory bit string instead uses the whole offset.
                if (i==1 && reg>=0 && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (m==ZYDIS_MNEMONIC_BT || m==ZYDIS_MNEMONIC_BTS ||
                     m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTC)) {
                    if (!read(s,op.reg.value,8)) return false;
                    continue;
                }
                // CPUID leaves 0 and 1 have no ECX subleaf. Suppress
                // only this implicit read, keeping all four outputs.
                if (m==ZYDIS_MNEMONIC_CPUID && reg==1 &&
                    (numbers.registers[0].zero&0xfffffffeu)==0xfffffffeu) continue;
                if (!unix_abi && reg>=0 && s.stack[reg]!=no_stack && s.stack[reg]>=8 &&
                    m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST && !(move_to_home && i==1) &&
                    !(typed_vectors && ins.meta.category==ZYDIS_CATEGORY_CMOV && op.size==64 && dst>=0 &&
                      s.stack[dst]>=8 && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                      stack_base(s,ops[1].reg.value)>=8) &&
                    !(i==0 && op.size==64 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                      ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) {
                    input_conflict=true;
                    return false;
                }
                if (!i && reg==0 && m==ZYDIS_MNEMONIC_PUSH && op.size==64 &&
                    s.values[0].origin==1 && pushed_allocation(s)) continue;
                // A conventional save of an untouched nonvolatile register
                // does not make it a function input.
                if (reg>=0 && op.size==64 && (nonvolatile&(1u<<reg)) && s.values[reg].origin==reg+1 &&
                    ((!i && m==ZYDIS_MNEMONIC_PUSH) || (i==1 && m==ZYDIS_MNEMONIC_MOV &&
                        ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && stack_base(s,ops[0].mem.base)!=no_stack)))
                    continue;
                if (reg<0 && (s.vector || has_lane_copies)) {
                    auto sources=s.vector&vector_parts(ins,ops,i,false);
                    const auto x=xmm_id(op.reg.value);
                    if (has_lane_copies && x>=0 && x<16) sources|=s.xmm_origins[x];
                    const auto transfer=sources && !unix_abi && (!depth || scalar_helper) && !layout ?
                        xmm_lane_transfer(ins,ops,i,sources) : std::nullopt;
                    if (transfer) {
                        carried_lanes|=*transfer;
                        // A prior scalar write can leave only the high
                        // lanes from entry. Keep tracking those lanes, but
                        // do not open a new low scalar input for them.
                        has_lane_copies=true;
                        pending_vectors|=*transfer&15;
                        if (extended && xmm_full_copy(ins)) scalar_vectors|=*transfer&15;
                    } else if (sources && !scalar_input(sources,ins,ops,i,carried_lanes)) {
                        input_conflict=true;
                        return false;
                    }
                }
                if (mask_reads && i<2 && masks_origins(s,op,numbers.operand(ops[1-i]))) continue;
                // SETcc often defines only the low byte before a
                // full-width CMOV. Ignore stale source bytes only when
                // every continuation discards those destination lanes.
                if (!unix_abi && i==1 && reg>=0 && dst>=0 && dst!=4 &&
                    ins.meta.category==ZYDIS_CATEGORY_CMOV && op.size>=16 &&
                    s.values[reg].origin && !(s.preserved&(1u<<reg))) {
                    const auto live=s.values[reg].bytes&register_bytes(op.reg.value,op.size);
                    if (live && !(live&1)) {
                        const unsigned watch=1u<<dst;
                        if (killed_before_read(s.off,watch,live)&watch) continue;
                    }
                }
                // Carry and borrow can affect higher bytes but never lower
                // ones. Check flag consumers independently of data uses.
                if (!unix_abi && !i && reg>=0 && op.size>=32 && reg!=4 && s.values[reg].origin &&
                    (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                    ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto live=s.values[reg].bytes&register_bytes(op.reg.value,op.size);
                    if (live && !(live&1) && !(s.preserved&(1u<<reg)) &&
                        replaces_result_flags(s.off,true)) {
                        residual=s.values[reg];
                        residual.bytes=static_cast<unsigned char>(
                            (~0u<<std::countr_zero(live))&register_bytes(op.reg.value,op.size));
                        continue;
                    }
                }
                if (!unix_abi && reg>=0 && dst>=0 && i<2 && op.size>=32 && s.values[reg].origin &&
                    (m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND)) {
                    const auto live=s.values[reg].bytes&register_bytes(op.reg.value,op.size);
                    if (live && !(live&1)) {
                        // A compiler can merge byte predicates with a
                        // dword operation after SETcc. Keep the stale
                        // nonvolatile lanes until overwritten, including
                        // across branches. A wide use still conflicts.
                        const auto source=1u<<(s.values[reg].origin-1);
                        if (dst!=4 && op.size==32 && (nonvolatile&source) &&
                            (!residual.origin || residual.origin==s.values[reg].origin) &&
                            replaces_result_flags(s.off)) {
                            residual={s.values[reg].origin,static_cast<unsigned char>(live|residual.bytes)};
                            continue;
                        }
                        const auto use=upper_use(s.off,dst,live);
                        if (use==UpperUse::Dead) continue;
                        if (use==UpperUse::ReturnOnly && !depth && !layout && !leaf_only &&
                            (initial_args&(1u<<(s.values[reg].origin-1)))) {
                            // Without a declared return width, high bits
                            // surviving only in RAX are ambiguous. Require
                            // an independently established caller setup.
                            frontier|=1u<<(s.values[reg].origin-1);
                            incomplete=true;
                            continue;
                        }
                        // An immediate mask preserves byte positions. If
                        // the short lookahead cannot decide the data use,
                        // follow the stale lanes through the regular flow.
                        if (use==UpperUse::Unknown && !i && dst!=4 && !(s.preserved&(1u<<reg)) &&
                            ins.operand_count_visible==2 && (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                            ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) &&
                            replaces_result_flags(s.off)) {
                            residual={s.values[reg].origin,static_cast<unsigned char>(live)};
                            continue;
                        }
                    }
                }
                // A local whose address is live can be an output slot.
                // Its pre-call spill alone cannot establish a forwarded
                // input through an otherwise unresolved helper.
                if (depth && !unix_abi && !layout && i==1 && reg>=0 && m==ZYDIS_MNEMONIC_MOV &&
                    s.values[reg].origin==reg+1 && !reads[reg] && (initial_args&(1u<<reg)) &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && frame_slot(ops[0],ins.address_width) &&
                    ops[0].mem.base==ZYDIS_REGISTER_RSP && s.stack[4]!=no_stack &&
                    ops[0].mem.disp.value>=32) {
                    const auto offset=ops[0].mem.disp.value+s.stack[4];
                    if (offset<0 && offset!=no_stack && std::ranges::find(s.stack,offset)!=s.stack.end()) {
                        frontier|=1u<<reg;
                        incomplete=true;
                        continue;
                    }
                }
                if (!unix_abi && i==1 && reg>=0 && (op.size==32 || op.size==64) &&
                    (m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_MOVQ ||
                     m==ZYDIS_MNEMONIC_VMOVD || m==ZYDIS_MNEMONIC_VMOVQ) &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    ZydisRegisterGetClass(ops[0].reg.value)==ZYDIS_REGCLASS_XMM &&
                    (s.values[reg].origin || (s.preserved&(1u<<reg)))) {
                    const auto bits=shuffled_width(s.off,ops[0].reg.value,op.size);
                    if (bits<op.size) {
                        if (bits && !read(s,op.reg.value,bits)) return false;
                        continue;
                    }
                }
                if (!read(s,op.reg.value,op.size)) return false;
                // A conditional use can inform the legacy aggregate, but
                // cannot certify a use on the initial straight-line path.
                if (take_entry_reads && reg>=0 && op.size==32 &&
                    (op.actions&ZYDIS_OPERAND_ACTION_READ) &&
                    !(op.actions&ZYDIS_OPERAND_ACTION_CONDREAD) &&
                    ins.meta.category!=ZYDIS_CATEGORY_CMOV) {
                    const auto v=s.values[reg];
                    if (v.origin && (v.bytes&15)==15) step_read32|=1u<<(v.origin-1);
                }
            }
        }

        const auto number=dst>=0 && (ops[0].actions&ZYDIS_OPERAND_ACTION_WRITE) ?
            numbers.result(ins,ops,dst,copy_src,clear,s.off-ins.length+1) : InputValues::Value{};
        const auto prior=s.values;
        const auto prior_stack=s.stack;
        const auto prior_bounds=s.bounds;
        const auto copy_result=copy ? s.call_results[copy_src] : 0;
        const auto latest=copy && (s.copies&(1u<<copy_src));
        const auto prior_narrow=s.narrow_values;
        unsigned field=0;
        bool member=false,address=false;
        if ((member_tails || (!depth && !unix_abi && !layout && dst==0 && load_from_memory)) &&
            dst>=0 && ops[0].size==64 && ins.address_width==64) {
            if (load_from_memory && m==ZYDIS_MNEMONIC_MOV) {
                const auto &mem=ops[1].mem;
                const int src=gpr_number(mem.base);
                if (src>=0) {
                    const auto v=prior[src];
                    const auto origin=v.origin && v.bytes==255 ? (1u<<(v.origin-1))&initial_args : 0u;
                    const bool object=origin || ((s.member|s.address)&(1u<<src));
                    if (mem.index==ZYDIS_REGISTER_NONE) {
                        if (dst==0 && mem.disp.value>0)
                            field=origin&~(s.stored|s.forwarded_stores|s.passed_addresses);
                        member=object;
                        // A private reload is a possible object base, never
                        // a loaded callback or proof the pointer was read.
                        address=restored.inputs && !restored.result && !s.frame_escaped &&
                            !s.bounded(4) && s.stack[4]!=no_stack && restored.at>=s.stack[4]+32;
                    } else address=object;
                } else {
                    address=mem.base==ZYDIS_REGISTER_RIP && mem.index==ZYDIS_REGISTER_NONE;
                    member=address && member_tails &&
                        AbiBody::callback_cell(image,{base,base+extent},base+s.off-ins.length,ins,ops[1]);
                }
            } else if (copy) {
                member=s.member&(1u<<copy_src);
                address=s.address&(1u<<copy_src);
            } else if (m==ZYDIS_MNEMONIC_LEA && ops[1].mem.index!=ZYDIS_REGISTER_NONE) {
                const int src=gpr_number(ops[1].mem.base);
                address=src>=0 && (s.member&(1u<<src));
            }
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=ops[i];
            if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(op.reg.value);
            if (member_tails && id>=0) {
                const auto bit=1u<<id;
                s.retain_members(~bit);
                if (!i && member) s.member|=bit;
                if (!i && address) s.address|=bit;
            }
            if (id==0) {
                changed_rax=true;
                s.field_result=!i ? field : 0u;
                s.swap_exit=false;
            }
            if (id==1) {
                numbers.repeat=-1;
                if (!i && op.size>=32 && op.actions==ZYDIS_OPERAND_ACTION_WRITE) {
                    if (clear) numbers.repeat=0;
                    else if (m==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                             ops[1].imm.value.u<=stack_limit)
                        numbers.repeat=static_cast<int>(ops[1].imm.value.u);
                }
            }
            if (id>=0) {
                if (!depth && !unix_abi) {
                    if (!i && id!=4) s.facts.assign(id,ins,ops,clear);
                    else s.facts.retain(~(1u<<id));
                }
                s.copies&=~(1u<<id);
                s.preserved&=~(1u<<id);
                numbers.reloaded&=~(1u<<id);
                untouched&=~(1u<<id);
            } else if (untouched_xmm) {
                const auto x=xmm_id(op.reg.value);
                if (x>=0 && x<6) untouched_xmm&=~(1u<<x);
            }
            if (op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) {
                if (id>=0 && s.values[id].origin) conditional_inputs|=1u<<(s.values[id].origin-1);
                if (id>=0) numbers.registers[id]={};
                if (id>=0 && op.size==64) s.narrow_values&=~(1u<<id);
                // One arm retains the entry bytes. A conditional stack
                // replacement cannot be represented by one coordinate.
                if (id>=0 && s.stack[id]!=no_stack && (i || op.size!=64 ||
                    ins.meta.category!=ZYDIS_CATEGORY_CMOV || !select_buffer(s,ops[1],id))) return false;
                continue;
            }
            if (id<0) {
                if (s.vector) vector_kill|=vector_parts(ins,ops,i,true);
                if (has_lane_copies) {
                    const auto x=xmm_id(op.reg.value);
                    if (x>=0 && x<16) {
                        auto &origin=s.xmm_origins[x];
                        if (origin && !i && !carried_lanes && !mask_constant) {
                            const auto effect=xmm_write(ins,ops,15);
                            if (!effect.known || effect.masked) return false;
                            for (unsigned j=0;j<4;++j)
                                if (effect.affected&(1u<<j)) origin&=~(255u<<(j*8));
                        } else origin=i ? 0 : carried_lanes;
                    }
                }
                continue;
            }
            if (id==4) {
                numbers.registers[id]={.base=!i && number.base};
                if (leaf_only || op.reg.value!=ZYDIS_REGISTER_RSP) return false;
                const auto frame=new_stack(s,ins,ops,i,numbers);
                numbers.changed_sp();
                if (!frame || *frame>0 || *frame < -int(stack_limit)) return false;
                s.outgoing=0;
                s.stack[4]=*frame;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_CDQE && id==0)
                numbers.write(op,id,{.zero=numbers.registers[0].zero&UINT32_MAX});
            else numbers.write(op,id,!i ? number : InputValues::Value{});
            s.stack[id]=no_stack;
            s.bounds&=~(1u<<id);
            s.aliases[id]=!i && op.size==64 ? (copy ? copy_alias : restored.inputs|home_move.possible_alias) : 0;
            if (op.size>=32) {
                s.call_results[id]=!i && op.size==64 ? restored.result : 0;
                s.narrow_values&=~(1u<<id);
                if (op.size==32 || clear) s.narrow_values|=1u<<id;
            }
            const auto written=register_bytes(op.reg.value,op.size);
            if (!i && residual.bytes) {
                s.values[id]=residual;
            } else if (copy && i==0) {
                s.values[id]=prior[copy_src];
                s.values[id].bytes &= written;
                // The original register had to lose its value. A copy
                // out and back with no intervening clobber says nothing.
                // A scratch register outside the argument bank is also
                // usable while its original bytes remain live.
                if (!depth && !unix_abi && (initial_args&(1u<<id)) && copy_src!=4 &&
                    !(initial_args&(1u<<copy_src)) && s.values[id].origin==id+1 &&
                    s.values[id].bytes==written && prior[id].origin!=id+1)
                    numbers.reloaded|=1u<<id;
                if (op.size==64) {
                    s.stack[id]=prior_stack[copy_src];
                    if (prior_bounds&(1u<<copy_src)) s.bounds|=1u<<id;
                    s.call_results[id]=static_cast<std::uint16_t>(copy_result);
                    if (latest) s.copies|=1u<<id;
                    if (prior_narrow&(1u<<copy_src)) s.narrow_values|=1u<<id;
                }
            } else if (!i && home_move.reload.origin) {
                auto &current=s.values[id];
                const auto preserved=op.size>=32 ? 0 : current.bytes&~written;
                if (home_move.reload.bytes&~written || (preserved && current.origin!=home_move.reload.origin)) {
                    input_conflict=true;
                    return false;
                }
                current=home_move.reload;
                current.bytes|=preserved;
                // A private home can replace the register copy. An
                // exposed home carries only possible_alias on reload.
                if (!depth && !s.frame_escaped && op.size>=32 && current.origin==id+1 &&
                    current.bytes==written && prior[id].origin!=id+1)
                    numbers.reloaded|=1u<<id;
            } else {
                if (op.size>=32) s.values[id]={};
                else s.values[id].bytes &= ~written;
                if (!i && op.size==64 && m==ZYDIS_MNEMONIC_AND && (prior_bounds&(1u<<id)) &&
                    ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                    std::has_single_bit(0-ops[1].imm.value.u) && 0-ops[1].imm.value.u<=stack_limit) {
                    const auto mask=std::min<std::uint64_t>(15,(0-ops[1].imm.value.u)-1);
                    s.stack[id]=prior_stack[id]-((prior_stack[id]+8)&int(mask));
                    s.bounds|=1u<<id;
                } else if (!i && indexed_address!=no_stack) {
                    s.stack[id]=indexed_address;
                    s.bounds|=1u<<id;
                } else if (!i && m==ZYDIS_MNEMONIC_LEA && op.size==64 && ops[1].mem.index==ZYDIS_REGISTER_NONE) {
                    const auto base_id=gpr_number(ops[1].mem.base);
                    const auto displacement=ops[1].mem.disp.value;
                    if (base_id>=0 && prior_stack[base_id]!=no_stack &&
                        displacement>=-int(stack_limit) && displacement<=int(stack_limit))
                        s.stack[id]=prior_stack[base_id]+static_cast<int>(displacement);
                    if (s.stack[id]!=no_stack && (prior_bounds&(1u<<base_id))) s.bounds|=1u<<id;
                } else if (!unix_abi && !i && op.size==64 && prior_stack[id]!=no_stack &&
                           (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto amount=ops[1].imm.value.s;
                    if (amount>=-int(stack_limit) && amount<=int(stack_limit))
                        s.stack[id]=prior_stack[id]+static_cast<int>(m==ZYDIS_MNEMONIC_ADD ? amount : -amount);
                    if (s.stack[id]!=no_stack && (prior_bounds&(1u<<id))) {
                        if (s.stack[id]>0) return false;
                        s.bounds|=1u<<id;
                    }
                }
            }
        }
        s.vector&=~vector_kill;
        return true;
    }

    bool outside_cleanups(U32 ip,U32 next) const {
        const auto piece=image.runtime_piece(base);
        if (!piece || !piece->win64_unwind || piece->entry_end!=piece->end) return false;
        const auto paths=ExceptionRootScan(image).get(*piece,false);
        return paths.gnu_roots && paths.cleanup_only &&
            std::none_of(paths.paths.begin(),paths.paths.end(),[&](const auto &pad) {
                return ip<pad.end && next>pad.begin;
            });
    }
    bool schedule_cleanup(const State &s,U32 ip,U32 next,bool tail) {
        // GCC call-site entries are sorted, non-overlapping half-open
        // ranges. A malformed range cutting through a call cannot prove
        // either the presence or the absence of its exceptional edge.
        const auto &paths=cleanups->paths;
        const auto found=std::upper_bound(paths.begin(),paths.end(),ip,
            [](U32 value,const auto &path) {return value<path.end;});
        if (found==paths.end() || next<=found->begin) return true;
        if (ip<found->begin || next>found->end || tail || found->entry<base ||
            found->entry-base>=bytes.size()) return false;
        // The exception record and selector supplant the normal result.
        // A callee's normal-return register preservation does not hold
        // during unwinding. Preserve frame coordinates and nonvolatiles.
        auto pad=s;
        pad.off=found->entry-base;
        pad.exceptional=true;
        pad.imports.call(false);
        const auto volatile_regs=initial_args|1u|(3u<<10);
        for (unsigned reg=0;reg<16;++reg) if (volatile_regs&(1u<<reg)) {
            pad.values[reg]={};
            pad.stack[reg]=no_stack;
            pad.bounds&=~(1u<<reg);
            pad.aliases[reg]=pad.call_results[reg]=0;
        }
        pad.narrow_values&=~volatile_regs;
        pad.flags=ZYDIS_CPUFLAG_DF;
        pad.unknown_direction=false;
        pad.copies=pad.separate=0;
        pad.preserved=pad.field_result=0;
        pad.retain_members(nonvolatile);
        pad.facts.retain(nonvolatile);
        pad.clobber_volatile_xmm();
        const auto at=graph->index_at(found->entry);
        if (at==FunctionCFG::absent) return missing(pad);
        return graph->external(graph->owner[at]) && arrive(at,pad);
    }
    struct Continuation {
        bool stop=false;
        bool fixed_import=false;
        unsigned kept=0;
        std::array<U32,6> origins{};

        void remember(const State &s,unsigned mask) {
            for (;mask;mask&=mask-1) {
                const auto i=std::countr_zero(mask);
                const auto source=s.xmm_origins[i]|(i<4 ? s.vector&(0x01010101u<<i) : 0u);
                if (!(source&15)) continue;
                kept|=1u<<i;
                origins[i]=source;
            }
        }
        // Only a real use in this continuation can revive a saved
        // scalar. A join or a second call ends this local proof.
        bool consume(State &s,const Ins &ins,const Operand *ops) {
            if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) {
                kept=0;
                return false;
            }
            unsigned killed=0,used=0;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=ops[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto reg=xmm_id(v.reg.value);
                if (reg<0 || reg>=6 || !(kept&(1u<<reg))) continue;
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) killed|=1u<<reg;
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || zero(ins,ops)) continue;
                const auto parts=xmm_use_lanes(ins,ops,reg);
                if (parts!=1 && parts!=3 && !xmm_full_copy(ins)) continue;
                s.xmm_origins[reg]=origins[reg];
                used|=1u<<reg;
            }
            kept&=~(killed|used);
            return used!=0;
        }
    };
    // When earlier helpers used up the shared allowance, an unexamined
    // direct call may be the sole consumer of a forwarded position.
    // Check only that helper. It gets no allowance for new descendants.
    InputProbe late_helper(const State &s,U32 target) {
        InputProbe partial;
        partial.limited=true;
        if ((depth && depth!=2) || layout || leaf_only || unix_abi || !late_work || !late_targets) return partial;
        for (const auto reg:slots) {
            const auto v=s.values[reg];
            if (!v.origin || !(initial_args&(1u<<(v.origin-1))) || reads[v.origin-1] ||
                (v.bytes!=255 && v.bytes!=15)) continue;
            // At the ordinary depth boundary, follow only a displaced
            // entry register passed straight to the next helper.
            if (depth && (v.origin==reg+1 || arrivals.rows.size()!=1 || s.off>48)) continue;
            --late_targets;
            // At depth two the extra walk checks the active caller chain.
            // Restrict reuse to the same parent, including on a root retry.
            used_late_helper=true;
            Budget local{budget,late_work,1};
            local.active=budget.active;
            const auto proof=inspect(image,target,local,depth+1);
            late_work=local.instructions;
            // Only the complete child below can settle an untouched
            // position. Even a returning leaf can save a dead register
            // to a home, or pass the address to an opaque call.
            const auto &args=proof.inputs;
            if (!local.cycles && args.resolved && !args.bounded_body &&
                !args.required && !args.unresolved && !args.encoded) return proof;
            // An opaque transfer can leave the return open after
            // a real prefix read. The local walk must have finished
            // without any new dependency before that prefix suffices.
            // Keep only positive widths, never any negative evidence.
            const bool visited=!proof.limited && late_work && !local.dependencies;
            if (!depth && !local.cycles && (proof.normal_return || visited) && !proof.stack_bytes &&
                args.count && !args.resolved && !args.bounded_body && !args.encoded && !args.vectors &&
                !args.required && !proof.returned && !proof.stored) {
                if (!proof.normal_return) {
                    for (unsigned i=0;i<args.count && i<4;++i)
                        if (!(args.unresolved&(1u<<i))) partial.helper_bits[i]=args.bits[i];
                    return partial;
                }
                partial.inputs.count=args.count;
                partial.inputs.bits=args.bits;
                partial.inputs.unresolved=args.unresolved;
                return partial;
            }
            break;
        }
        return partial;
    }
    bool transfer(State &s,const Ins &ins,const Operand *ops,bool tail,Continuation *next=nullptr,unsigned reloaded=0) {
        tail_transfer|=tail;
        if (depth==1 && !unix_abi) s.external_effect=true;
        first_cell_only=false;
        const auto &dest=ops[0];
        if (s.scratch) {
            input_conflict=true;
            return false;
        }
        if (tail && (s.stack[4] || s.bounded(4))) return false;
        if (!tail && ((s.stack[4]+8)%16 || (!unix_abi && s.stack[4]>-32))) return false;
        if (dest.type==ZYDIS_OPERAND_TYPE_REGISTER && !read(s,dest.reg.value,64)) return false;
        if (dest.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // A near CALL consumes the complete function pointer even
            // when the indirect callee's prototype remains unknown.
            const bool stack_target=!tail && !depth && !unix_abi && !layout &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && dest.size==64 &&
                dest.mem.base==ZYDIS_REGISTER_RSP && dest.mem.index==ZYDIS_REGISTER_NONE;
            if (!memory(s,base+s.off-ins.length,dest,64,false,nullptr,nullptr,false,stack_target)) return false;
        }
        InputProbe child;
        U32 callee=0;
        const auto site=tail ? ImportSite::General : ImportSite::OrdinaryCall;
        unsigned unchanged_self=0;
        if (!unix_abi && (dest.type==ZYDIS_OPERAND_TYPE_MEMORY ||
            (dest.type==ZYDIS_OPERAND_TYPE_REGISTER && s.imports.live))) {
            const auto name=dest.type==ZYDIS_OPERAND_TYPE_MEMORY ?
                ordinary_import_target_name(image,base+s.off-ins.length,ins,dest) :
                s.imports.name(image,base+s.off-ins.length,ins,dest);
            child=runtime_probe(name,nullptr,site);
            // A retained IAT value proves an ordinary imported argument
            // layout. It must not suppress a continuation that CFG and
            // unwind recovery still retain for this indirect transfer.
            if (dest.type==ZYDIS_OPERAND_TYPE_REGISTER && !child.closed_return &&
                !child.header_parameters && (!child.stack_bytes || child.end!=CallEnd::Returns)) child={};
            if (next) next->fixed_import=child.inputs.resolved && child.inputs.encoded;
        }
        if (dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative) {
            const auto destination=std::int64_t(base)+s.off+dest.imm.value.s;
            if (destination>=base && destination<std::int64_t(base)+extent && !tail) {
                // Passing an unchanged register back to the same slot
                // cannot introduce a read that the body itself lacks.
                // Keep permutations, home copies and all return aliases
                // open. Never use a recursive result to prove the entry.
                if (destination!=base || depth || unix_abi || layout || leaf_only ||
                    possible_handler || cleanups || shared_lifetime) return false;
                self_call=s.after_self_call=true;
                // A self edge supplies no argument types. Check only
                // whether its local outgoing stores agree with independent
                // entry reads. Preserve the distinction between all / any.
                self_supplied&=s.frame_escaped ? 0 : s.outgoing;
                self_union|=s.outgoing;
                for (auto reg:slots)
                    if (s.values[reg].origin==reg+1 && s.values[reg].bytes==255)
                        unchanged_self|=1u<<reg;
            } else if (destination>0 && destination<=UINT32_MAX) {
                const auto at=static_cast<U32>(destination);
                callee=at;
                if (!unix_abi) child=import_probe(image,at,site);
                if (next) next->fixed_import=child.inputs.resolved && child.inputs.encoded;
                if (!unix_abi && !child.inputs.resolved && child.end==CallEnd::Returns)
                    child=guarded_transfer(image,at);
                // Permit a longer chain of short, straight tail forwarders.
                // Ordinary calls still share the fixed shallow depth budget.
                if (!child.inputs.resolved && child.end==CallEnd::Returns &&
                    (depth<2 || (tail && arrivals.rows.size()==1 && s.off<=32))) {
                    ++budget.dependencies;
                    const auto end=budget.active.begin()+depth+1;
                    const auto previous_cycles=budget.cycles;
                    if (std::find(budget.active.begin(),end,at)!=end) ++budget.cycles;
                    else {
                        bool skipped=false;
                        child=inspect(image,at,budget,depth+1,&skipped);
                        if (skipped && !tail) child=late_helper(s,at);
                    }
                    if (budget.cycles!=previous_cycles) uncertain_flow=rejected_flow=true;
                } else if (depth==2 && !tail && !child.inputs.resolved && child.end==CallEnd::Returns) {
                    child=late_helper(s,at);
                }
            }
        }
        if ((child.inputs.unsupported_vectors && s.extra_xmm) ||
            s.extra_xmm.transferred()) {
            unsupported_vectors=input_conflict=true;
            return false;
        }
        if (!depth) deferred_stop|=child.deferred_stop;
        bool passes_frame=false,passes_home=false;
        if (!unix_abi) {
            for (unsigned i=0;i<win.size();++i) {
                const auto reg=win[i];
                const auto address=s.stack[reg];
                if (address==no_stack) {
                    // A complete copy keeps the same byte coordinates
                    // through a direct CALL or a frame-restored tail.
                    const auto v=s.values[reg];
                    if (depth && v.bytes==255 && v.origin && (initial_args&(1u<<(v.origin-1))))
                        writes[win64_abi.ordinal(v.origin-1)].include(child.writes[i]);
                    continue;
                }
                passes_frame=true;
                passes_home|=address>=8;
                if (!depth && !layout && !extended && !s.bounded(reg)) {
                    auto changed=child.writes[i].incoming(address);
                    // Only the first incoming slot can be handed off
                    // directly. A read cannot cancel a previous write.
                    if (address==40 && (child.first_load&(1u<<reg)))
                        changed=changed&~StackMask::bytes(0,8);
                    s.posted|=changed;
                }
            }
        }
        if (!depth && tail && !unix_abi && !layout && !extended) {
            // Multiple destinations and escaping frame addresses prevent
            // a later, independent check of the same incoming area.
            const auto to=dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative ?
                std::int64_t(base)+s.off+dest.imm.value.s : 0;
            if (passes_frame || s.frame_escaped || s.replaced || to<=0 || to>=UINT32_MAX ||
                (stack_tail && stack_tail!=to)) stack_tail=UINT32_MAX;
            else stack_tail=static_cast<U32>(to);
        }
        if (child.stack_bytes) {
            // Only an exact direct jump with the entry RSP restored
            // forwards incoming slots. An ordinary call has a distinct
            // outgoing area. Never treat its local writes as inputs.
            if (tail && !layout && !unix_abi) {
                // A pointer passed by this jump can alias the inherited
                // stack even if no address escaped before the jump.
                const bool isolated=child.reads_stack_only && !s.frame_escaped &&
                    !(passes_frame && !child.frame_only);
                const bool unchanged=isolated && !(child.stack_bytes&s.replaced);
                // An outer function may reuse its argument slots for a
                // different tail call. Require all the child's reads to
                // be supplied by writes on this path. None of these bytes
                // establish the parent's inputs, including their widths.
                // The parent must independently consume each position
                // and the caller trial still has to find matching peers.
                const bool replaced=!depth && !s.frame_escaped && !passes_frame && !stack_argument_address &&
                    ((isolated && child.inputs.resolved) || child.local_stack_reads) && !child.inputs.vectors &&
                    !(child.stack_bytes&~s.replaced) && stack_bytes.slots()>=child.stack_bytes.slots();
                if (!depth && ((!unchanged && !replaced) || extended || leaf_only || shared_lifetime)) {
                    input_conflict=true;
                    return false;
                }
                stack_overwrite|=!unchanged;
                inherited_stack=true;
                if (!replaced) {
                    if (depth) stack_bytes|=child.stack_bytes;
                    else observe_entry(s,child.stack_bytes);
                }
            } else if (tail || (child.stack_bytes&~s.outgoing)) {
                input_conflict=true;
                return false;
            } else consumed_outgoing|=child.stack_bytes;
        }
        s.outgoing=0;
        // Compose the guarantee across a chain of local helpers. Any
        // opaque call or any write on any arm removes the guarantee.
        untouched&=child.untouched;
        untouched_xmm&=child.untouched_xmm;
        // A final jump to code with no normal return cannot change
        // RAX on the returning arm. Track at most one such destination.
        // Still process the jump's inputs and all possible aliases.
        if (depth==1 && !unix_abi && !changed_rax) {
            const auto to=tail && dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative ?
                std::int64_t(base)+s.off+dest.imm.value.s : 0;
            if (to<=0 || to>=UINT32_MAX || (rax_tail && rax_tail!=to)) changed_rax=true;
            else {
                rax_tail=static_cast<U32>(to);
                rax_branch=base+s.off-ins.length;
            }
        }
        unsigned home_aliases=0;
        if (!unix_abi) {
            U32 exposed=~0u;
            if (passes_home) {
                // A verified single-pointer helper may update that home
                // without clobbering an adjacent saved argument. Keep the
                // addressed cell open. Later calls and indirect writes
                // still see an escaped frame and invalidate all remaining
                // copies. The child's closed bank excludes unused GPRs.
                const auto home=s.stack[win[0]];
                if (child.writes_first_cell && !tail && !s.frame_escaped && home>=8 && home<40 && !(home%8)) {
                    const auto mask=255u<<(home-8);
                    if ((s.home_origins&mask)==mask && (s.home_origins&~mask)) {
                        exposed=mask;
                        // The write bound does not exclude reading or
                        // returning a pointer contained in another home.
                        home_aliases=homed_arguments(s);
                    }
                }
                defer(s,home_aliases ? initial_args : 0u);
                if (depth || layout || extended || tail || leaf_only || shared_lifetime) input_conflict=true;
                // A same-slot scalar store proves the XMM use directly.
                // A GPR home still needs the extra caller-side check.
                for (auto reg:slots) {
                    const auto address=s.stack[reg];
                    if (address==no_stack || address<8) continue;
                    if (address>=40 || address%8) {input_conflict=true; break;}
                    const unsigned index=(address-8)/8;
                    const auto held=((s.home_origins|s.home_exposed)>>(8*index))&255u;
                    // A pointer to the scratch dword may expose the
                    // high half as well. Only a separate full use can
                    // establish the original register at this ordinal.
                    if (held==0xf0 && (s.replaced_homes&(1u<<index)) && reads[win[index]]==64) {
                        reused_homes|=1u<<index;
                        continue;
                    }
                    if (!held && (typed_vectors&(1u<<index)) &&
                        ((s.scalar_homes>>(8*index))&255u)==(scalar_reads[index]==32 ? 15u : 255u))
                        continue;
                    // The compiler can reuse a home as scratch storage.
                    // Distinguish an untouched slot or complete scalar
                    // stores from a surviving or exposed entry copy.
                    if (!held && !depth && !layout && !extended && !tail && !leaf_only && !shared_lifetime) {
                        const auto cell=(s.home>>(8*index))&255u;
                        if (!cell || cell==15 || cell==255) {
                            scratch_homes|=1u<<index;
                            continue;
                        }
                    }
                    if (held!=255 && held!=15) {input_conflict=true; break;}
                    if (((s.home_origins>>(8*index))&255u)==held)
                        passed_homes[index]=std::max(passed_homes[index],std::uint8_t(held==255 ? 64 : 32));
                    require_home|=1u<<index;
                }
            }
            // The child's shadow area lies below our incoming home. If a
            // frame address crosses the call, the call can reach our home
            // through it unless the child's full probe rules out outside writes.
            if (!child.frame_only && (s.frame_escaped || passes_frame)) {
                s.frame_escaped=true;
                expose_home(s,exposed);
            }
            shared_stack|=tail || s.frame_escaped;
        }
        frame_only&=child.frame_only;
        const auto child_stores=mapped_origins(s,child.stored);
        const auto rax=!depth && !layout && !extended && !shared_lifetime && !leaf_only && !s.after_self_call ?
            child.rax : HelperRax::Unknown;
        // A helper that leaves RAX alone cannot erase an earlier
        // explicit destination echo. Track the alias even when it was
        // the helper that wrote through the pointer.
        const auto child_return=mapped_origins(s,child.returned)|
            (rax==HelperRax::Unchanged ? pointer_origins(s,0) : 0u);
        s.separate=0;
        if (child.separate && (child_stores&child_return)) {
            // The same pointer in two distinct slots may still be written
            // through one and returned through the other on a single path.
            for (auto reg:slots) if (child.separate&(1u<<reg)) {
                const auto other=mapped_origins(s,(child.stored|child.returned)&~(1u<<reg));
                s.separate|=pointer_origins(s,reg)&~(other|s.stored|s.forwarded_stores);
            }
        }
        s.forwarded_stores|=child_stores;
        stored_inputs|=child_stores;
        const auto &child_inputs=child.inputs;
        // A verified local helper is a scalar consumer in its caller.
        // Only the low words reaching the helper count. Their original
        // argument positions may differ from the outgoing register.
        for (auto mask=unsigned(child_inputs.vectors);mask;mask&=mask-1) {
            const unsigned slot=std::countr_zero(mask);
            const auto bits=child_inputs.bits[slot];
            const auto source=(s.vector&(0x01010101u<<slot))|s.xmm_origins[slot];
            if (!source) continue;
            if (layout || (bits!=32 && bits!=64) ||
                !consume_scalar(source,bits==32 ? 1u : 3u,true)) {
                input_conflict=true;
                return false;
            }
        }
        // A wrapper can move a scalar into a different outgoing
        // position, including when the helper has its own stack bank.
        // Do not interpret an untouched XMM or an untyped copy alone
        // as a read. Leave the helper's unresolved slots and all
        // possible return aliases intact.
        if (child.helper_vectors && !depth && !tail && !layout && !extended &&
            !shared_lifetime && has_lane_copies && !unix_abi) {
            bool used=false;
            for (unsigned i=0;i<4;++i) {
                if (!(child.helper_vectors&(1u<<i))) continue;
                const auto source=s.xmm_origins[i];
                if (!(source&15)) continue;
                if (!consume_scalar(source,child.helper_bits[i]==32 ? 1u : 3u,true)) {
                    input_conflict=true;
                    return false;
                }
                used=true;
            }
            // A qword fed to an XMM load can also be a spilled input
            // address. The scalar walk does not track a pointer moved
            // back from XMM, so do not use it across such a spill.
            if (used && child.stack_bytes) {
                const auto start=s.stack[4]+32;
                const auto end=start+int(8*child.stack_bytes.slots());
                for (const auto &slot:std::span(s.saved).first(s.saved_count))
                    if (slot.at<end && (s.bounded(4) || start<slot.at+8)) {
                        input_conflict=true;
                        return false;
                    }
            }
            if (used) for (unsigned i=0;i<4;++i) {
                if (child.helper_vectors&(1u<<i)) continue;
                const auto width=child.helper_bits[i];
                if (width && !observe(s.values[slots[i]],register_bytes(ZYDIS_REGISTER_NONE,width))) return false;
            }
        }
        // A nested transfer has no call-site proof for a bounded layout.
        // Keep its positive reads while recording the possible extra inputs.
        if (!child_inputs.resolved || child_inputs.bounded_body) {
            if (child_inputs.bounded_body) {
                // An ordinary call has a separate outgoing area, checked
                // above. A work limit inside it doesn't cut an edge in
                // our own graph. Keep all possible slot and alias escapes,
                // and require a fresh or bounded setup at our caller.
                // A tail transfer shares the caller's stack arguments.
                if (!tail && !depth && !layout && !unix_abi && !s.frame_escaped)
                    bounded_callee=true;
                else uncertain_flow=rejected_flow=true;
            }
            // A nested helper can overwrite an input on every path
            // even when a different slot reaches an opaque operation.
            auto excluded=child.unused|child.overwritten|unchanged_self;
            if (!depth && !unix_abi && !layout && !tail && !leaf_only && silent_work &&
                !child_inputs.resolved && !child_inputs.encoded && !unchanged_self &&
                dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative) {
                // Restrict the negative proof to unchanged entry values.
                // Copies, aliases, homed inputs and positive observations
                // are handled by the original argument analysis below.
                const auto target=std::int64_t(base)+s.off+dest.imm.value.s;
                unsigned pending=0;
                for (unsigned i=0;i<slots.size();++i) {
                    const auto reg=slots[i];
                    const auto v=s.values[reg];
                    if (v.origin==reg+1 && v.bytes==255 && !reads[reg] && !child_inputs.bits[i] &&
                        !(child_inputs.required&(1u<<i))) pending|=1u<<reg;
                }
                pending&=~(excluded|frontier);
                if (pending && target>0 && target<=UINT32_MAX) {
                    const auto allowed=silent_work;
                    excluded|=silent_inputs(static_cast<U32>(target),silent_work,4,pending);
                    budget.reviews+=allowed-silent_work;
                }
            }
            defer(s,excluded);
            if (!depth && !unix_abi && !layout) {
                displaced|=homed_arguments(s);
                for (auto reg:slots) {
                    if (child.unused&(1u<<reg)) continue;
                    const auto v=s.values[reg];
                    if (v.origin && (v.origin!=reg+1 || v.bytes!=255))
                        displaced|=1u<<(v.origin-1);
                }
            }
            // A value copied into a different outgoing argument register
            // remains useful evidence even when the next callee is opaque.
            // For the original register, distinguish an actual restore
            // from an untouched value surviving to this call.
            if (!depth && !unix_abi && !shared_lifetime) {
                for (unsigned i=0;i<slots.size();++i) {
                    const auto reg=slots[i];
                    if (child.unused&(1u<<reg)) continue;
                    const auto v=s.values[reg];
                    if (!tail && !passes_home && (child.entry_deref&(1u<<reg)) &&
                        v.origin==reg+1 && v.bytes==255) passed_deref|=1u<<reg;
                    if (!v.origin || !(initial_args&(1u<<(v.origin-1)))) continue;
                    const auto source=v.origin-1u;
                    const bool restored=v.origin==reg+1;
                    if (restored && (tail || passes_home || !(reloaded&~excluded&(1u<<reg)))) continue;
                    // Keep the transported width as a caller obligation.
                    // Observing it as a complete child input here would
                    // allow a missing or partial setup at a sibling site.
                    const bool prefix=child.limited && !child.helper_vectors && !child_inputs.count &&
                        ((v.bytes==15 && child.helper_bits[i]==32) || (v.bytes==255 && child.helper_bits[i]==64));
                    if (child.limited && !prefix && (i>=child_inputs.count || !child_inputs.bits[i] ||
                        ((child_inputs.vectors|child_inputs.required)&(1u<<i)))) {
                        if (callee && !reads[source] && (v.bytes==15 || v.bytes==255))
                            deferred_inputs.push_back({callee,base+s.off-ins.length,static_cast<unsigned char>(source),
                                                       static_cast<unsigned char>(i),v.bytes});
                        continue;
                    }
                    record_transfer(source,restored,v.bytes);
                }
            }
        }
        else if (child_inputs.corroborate) retain_alternatives(s);
        // Passing an address to one helper does not make it a candidate
        // return of every later helper. Keep the cumulative escape set
        // for explicit restores, but carry a separate set on each result.
        s.passed_addresses|=home_aliases;
        unsigned candidates=home_aliases;
        for (unsigned i=0;i<slots.size();++i) {
            if ((child_inputs.vectors&(1u<<i)) ||
                (child_inputs.resolved && !child_inputs.bounded_body && child_inputs.bits[i]!=64)) continue;
            const auto reg=slots[i];
            if (child.unused&(1u<<reg)) continue;
            if (unix_abi) {
                const auto v=s.values[reg];
                if (v.origin && v.bytes==255) s.passed_addresses|=1u<<(v.origin-1);
                continue;
            }
            const auto origins=pointer_origins(s,reg);
            s.passed_addresses|=origins;
            if (child.possible_returns&(1u<<reg)) candidates|=origins;
            // A helper returning its argument can forward a previous
            // call's ambiguous pointer as well as a direct entry alias.
            if ((child.possible_returns|child.returned)&(1u<<reg))
                candidates|=s.call_results[reg]&initial_args;
        }
        if (unix_abi || !child_inputs.resolved || child_inputs.bounded_body)
            candidates=s.passed_addresses;
        // Keep a possible echo from an earlier opaque call distinct
        // from the direct alias above.
        if (rax==HelperRax::Unchanged) candidates|=s.call_results[0]&initial_args;
        for (unsigned i=0;i<child_inputs.count;++i) {
            if (child_inputs.vectors&(1u<<i)) continue;
            const auto v=s.values[slots[i]];
            if (!v.origin || !v.bytes) continue;
            if (i==1 && child.byte_character && !(v.bytes&1)) continue;
            if ((child_inputs.required|child_inputs.unresolved)&(1u<<i)) {
                frontier|=1u<<(v.origin-1);
                incomplete=true;
            } else if (child_inputs.bits[i] && !observe(v,register_bytes(ZYDIS_REGISTER_NONE,child_inputs.bits[i])))
                return false;
        }
        if (s.exceptional && tail && child.end==CallEnd::Returns) return false;
        if (cleanups && !schedule_cleanup(s,base+s.off-ins.length,base+s.off,tail)) return false;
        if (child.end!=CallEnd::Returns) {
            terminal_import|=child.inputs.encoded && child.end!=CallEnd::Resumes;
            // An exception can still enter local handlers with saved values.
            // Leave that path open; only the machine fall-through is absent.
            const bool resume=child.end==CallEnd::Resumes;
            if (cleanups) {
                if (resume && s.exceptional) cleanup_unwinds=true;
            } else if (possible_handler && (child.end==CallEnd::Unwinds ||
                       (resume && !outside_cleanups(base+s.off-ins.length,base+s.off)))) {
                if (!depth && !unix_abi && !tail) needs_cleanups=true;
                frontier|=initial_args;
                incomplete=uncertain_flow=rejected_flow=deferred_vectors=true;
            }
            exit_seen=true;
            if (next) next->stop=true;
            return true;
        }
        // The same width proof applies whether our RET follows or the
        // helper returns directly to our caller. A partial AL write
        // alone cannot establish this fact.
        const bool narrow=!child_return && (rax==HelperRax::Narrow ||
            (rax==HelperRax::Unchanged && !child.stored && (s.narrow_values&1u) &&
             !s.values[0].origin && !s.call_results[0] && !s.aliases[0]));
        if (tail) {
            const bool checked=child.closed_return && !child.stack_bytes && !child.inputs.stack[0] &&
                !passes_frame && !s.frame_escaped && !child.inputs.required && !child.inputs.unresolved;
            verified_tail|=checked;
            all_tails_closed&=checked;
            all_tails_fresh&=checked && child.supplies_rax;
            unverified_tail|=!child.returning_prefix || !child.inputs.resolved ||
                child.inputs.bounded_body || child.inputs.unresolved || child.inputs.required ||
                child.inputs.encoded || !child.reads_stack_only;
            if (dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative && child.returning_prefix)
                direct_tail=true;
            else if (!child_inputs.resolved || child_inputs.bounded_body ||
                     (child.normal_return && (child.stored&child.returned))) {
                open_tail=true;
                bounded_tails&=child.bounded_prefix;
                tail_return|=child.normal_return;
            }
            retain_alternatives(s);
            returned_inputs|=child_return;
            if (result_candidates((s.stored|s.forwarded_stores)&child_return&~s.separate)) return_storage=true;
            exit_seen=true;
            if (!child_inputs.resolved) uncertain_return=true;
            if (narrow) narrow_exit=derived_width=true;
            else {
                possible_returns|=candidates;
                indirect_return_storage|=result_candidates(s.stored&candidates);
            }
            return true;
        }
        // A compiler can keep an entry value in a volatile register
        // across a local helper whose actual writes it knows. Preserve
        // an original slot only past the helper's complete input bank.
        unsigned spare=0;
        if (child.untouched && child_inputs.resolved && !child_inputs.unresolved)
            for (unsigned i=child_inputs.count;i<slots.size();++i) spare|=1u<<slots[i];
        s.field_result=0;
        s.swap_exit=false;
        if (member_tails) {
            s.retain_members(nonvolatile);
            // A volatile value after a call can be the base of a field
            // access, never an intact input or a callback by itself.
            // Further arithmetic on it will clear this provenance.
            s.address|=(initial_args|(3u<<10)|(narrow ? 0u : 1u))&~child.untouched;
        }
        s.preserved&=child.untouched&spare;
        for (unsigned reg=0;reg<16;++reg) if ((initial_args|1u|(3u<<10))&(1u<<reg)) {
            const auto v=s.values[reg];
            if ((child.untouched&spare&(1u<<reg)) && v.origin==reg+1 && v.bytes==255)
                s.preserved|=1u<<reg;
            if (!(child.untouched&(1u<<reg)) || !v.origin || v.origin==reg+1 ||
                !(initial_args&(1u<<(v.origin-1)))) s.values[reg]={};
            s.aliases[reg]=0;
            s.stack[reg]=no_stack;
            s.bounds&=~(1u<<reg);
            s.call_results[reg]=0;
            s.narrow_values&=~(1u<<reg);
        }
        // A compiler can keep a scalar in a volatile lane across a
        // local helper whose complete body leaves that lane untouched.
        if (!depth && !layout && next && child.untouched_xmm)
            next->remember(s,child.untouched_xmm);
        const auto kept_extra=s.extra_xmm.retained(child.untouched_xmm);
        s.clobber_volatile_xmm();
        s.extra_xmm=kept_extra;
        s.flags=ZYDIS_CPUFLAG_DF;
        // The "came from a call" bit only guards checks on an encoded
        // return or on the outer query. In an anonymous helper, keep all
        // possible input aliases but let otherwise identical paths join.
        unknown_result_call|=!child.supplies_rax && !narrow;
        only_scalar_imports&=child.scalar_import;
        const auto result_tag=depth && !layout ? 0u : 1u;
        if (narrow) {
            s.narrow_values|=1u;
            derived_width=true;
        } else s.call_results[0]=unix_abi ? 1 : static_cast<std::uint16_t>(result_tag|candidates);
        s.copies=narrow || unix_abi || !(candidates|child_return) ? 0 : 1;
        s.aliases[0]=static_cast<std::uint16_t>(child_return);
        return true;
    }

    // LOCK changes atomicity but not the integer inputs of these memory
    // updates. Keep going through the ordinary address, write and flag
    // checks. A scalar CMPXCHG also reads the expected value and may
    // replace it. Require the decoded accumulator, including its read,
    // so an uninitialized RAX cannot be treated as a Win64 input.
    static bool atomic_update(const State &s,const Ins &ins,const Operand *ops) {
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || !ins.operand_count_visible ||
            ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || ops[0].mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_XACQUIRE|ZYDIS_ATTRIB_HAS_XRELEASE))) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_CMPXCHG) {
            if (ins.operand_count_visible!=2 || ins.operand_count<3 ||
                (ops[0].size!=32 && ops[0].size!=64) ||
                stack_base(s,ops[0].mem.base)!=no_stack || stack_base(s,ops[0].mem.index)!=no_stack ||
                s.stack[0]!=no_stack || ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                stack_base(s,ops[1].reg.value)!=no_stack) return false;
            return ops[2].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(ops[2].reg.value)==0 &&
                ops[2].size==ops[0].size && (ops[2].actions&ZYDIS_OPERAND_ACTION_READ) &&
                (ops[2].actions&ZYDIS_OPERAND_ACTION_CONDWRITE);
        }
        if ((ops[0].actions&ZYDIS_OPERAND_ACTION_READWRITE)!=ZYDIS_OPERAND_ACTION_READWRITE) return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_INC:case ZYDIS_MNEMONIC_DEC:
        case ZYDIS_MNEMONIC_ADD:case ZYDIS_MNEMONIC_SUB:
        case ZYDIS_MNEMONIC_AND:case ZYDIS_MNEMONIC_OR:case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_XADD:return true;
        default:return false;
        }
    }

    // A Win64 thread-relative scalar load has the usual address inputs.
    // Never apply flat stack coordinates to a segmented address.
    static bool thread_load(const State &s,const Ins &ins,const Operand *ops) {
        return ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(ops[0].reg.value)>=0 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].mem.segment==ZYDIS_REGISTER_GS &&
            stack_base(s,ops[1].mem.base)==no_stack && stack_base(s,ops[1].mem.index)==no_stack;
    }

    static bool allocation_sub(const MicroOp &op) {
        if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_SUB || op.ins->operand_count_visible!=2) return false;
        const auto args=op.operands;
        return args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[0].reg.value==ZYDIS_REGISTER_RSP &&
               args[1].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].reg.value==ZYDIS_REGISTER_RAX;
    }

    // The same fixed allocation proof used by stack lookups checks the
    // immediate size, CALL, SUB RSP,RAX and UNWIND_INFO together. Consume
    // the SUB here only after checking the helper preserves the ABI inputs.
    bool stack_allocation(State &s,const Ins &call,unsigned &consumed) {
        if (unix_abi || leaf_only || !call.raw.imm[0].is_relative || s.saved_count || extent>UINT32_MAX-base ||
            s.off>255 || s.off+3>bytes.size() || bytes[s.off]!=0x48) return false;
        const auto index=graph->index_at(base+s.off);
        const auto subtract=instruction(index);
        if (!allocation_sub(subtract)) return false;
        const auto &sub=*subtract.ins;
        const auto dest=std::int64_t(base)+s.off+call.raw.imm[0].value.s;
        if (dest<=0 || dest>UINT32_MAX || (dest>=base && dest<base+extent)) return false;
        // The function's last byte can belong to a chained unwind
        // region. Only the primary record describes this allocation.
        const auto frame=image.fixed_stack_allocation(base+s.off-call.length,true);
        if (!frame || frame->begin!=base || frame->end>base+extent ||
            base+s.off+sub.length>frame->body ||
            frame->bytes>stack_limit || s.stack[4]<static_cast<int>(frame->bytes)-int(stack_limit) ||
            !stack_helper(image,static_cast<U32>(dest))) return false;
        if (!stack_height(index,s)) {
            inconsistent_decode=true;
            return false;
        }
        consumed=index;
        s.outgoing=0;
        s.stack[4]-=static_cast<int>(frame->bytes);
        s.off+=sub.length;
        s.flags=ZYDIS_CPUFLAG_DF;
        return flags(s,sub);
    }

    // A forward overflow guard needs the preceding two contiguous
    // instructions of this trace, never the tail of a different arm.
    bool checked_increase(unsigned first,unsigned index,const InputValues &numbers) const {
        if (index<2) return false;
        const auto ops=graph->instructions;
        const auto &a=ops[index-2],&b=ops[index-1];
        if (a.ip<base+first || a.ip+a.length!=b.ip || b.ip+b.length!=ops[index].ip) return false;
        const auto lea=instruction(index-2),cmp=instruction(index-1);
        const auto pair=[](const MicroOp &op,ZydisMnemonic name) {
            return op && op.ins->mnemonic==name && op.ins->operand_count_visible==2 &&
                op.ins->address_width==64 && op.ins->operand_width==64;
        };
        if (!pair(cmp,ZYDIS_MNEMONIC_CMP) || !pair(lea,ZYDIS_MNEMONIC_LEA) ||
            cmp.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            cmp.operands[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto dst=cmp.operands[0].reg.value,source=cmp.operands[1].reg.value;
        const int id=gpr_number(source);
        const auto args=lea.operands;
        return dst!=source && id>=0 && args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[0].reg.value==dst &&
            args[1].type==ZYDIS_OPERAND_TYPE_MEMORY && args[1].mem.base==source &&
            args[1].mem.index==ZYDIS_REGISTER_NONE && args[1].mem.disp.value>0 &&
            std::uint64_t(args[1].mem.disp.value)<=numbers.registers[id].zero;
    }

    using Route=FunctionCFG::Route;
    struct Trace {
        State state;
        Continuation next;
        InputValues numbers;
        std::optional<bool> frame_equal,scalar_equal;
        bool testing_result=false,fixed_import=false,cutoff_prefix=false,bypassed=false;
        unsigned call_end=0,prefix_steps=0,origin=0,consumed=FunctionCFG::absent;
        U32 loop_store=0;
    };
    Trace begin(const State &s,unsigned &) {
        Trace trace{s};
        trace.origin=s.off;
        trace.cutoff_prefix=!s.off && !depth && unix_abi && !layout;
        trace.state.repeated_store=0;
        cursor={};
        if (s.off) entry_prefix=false;
        return trace;
    }
    Route step(Trace &trace,unsigned index,const FlowInstruction &current) {
        auto &[s,next,numbers,frame_equal,scalar_equal,testing_result,fixed_import,cutoff_prefix,
               bypassed,call_end,prefix_steps,origin,consumed,loop_store]=trace;
        auto &stack_values=s.stack_values;
        if (consumed!=FunctionCFG::absent) {
            if (index!=std::exchange(consumed,FunctionCFG::absent) || current.ip+current.length!=base+s.off) {
                inconsistent_decode=true;
                return Route::Reject;
            }
            return Route::Fall;
        }
        if (current.ip!=base+s.off) {
            inconsistent_decode=true;
            return Route::Reject;
        }
        // An already scheduled state at the join starts without local
        // bit facts. It can subsume the fall-through only after the same
        // origin, frame, store and flag checks as an explicit branch.
        if (!unix_abi && s.off!=origin && points[index].first!=FunctionCFG::absent) {
            next.kept=0;
            if (arrivals.offer(points[index],index,s,*this,capacity(),nullptr,true)==false) return Route::Done;
        }
        if (!remaining || (!pending_rows && !budget.instructions && !refine)) {
            local_cutoff|=!remaining && (budget.instructions || pending_rows);
            cutoff(s);
            return Route::Done;
        }
        // A full replay pays once for each new instruction and once
        // per pair of repeat visits. Every visit spends helper work.
        const bool repeat=path_limit==max_paths && points[index].height.has_value();
        if (!repeat || !(revisited++&1)) --remaining;
        if (pending_rows) --pending_rows;
        else budget.rows(1);
        const auto op=instruction(index);
        if (!op || !stack_height(index,s)) {
            inconsistent_decode=true;
            return Route::Reject;
        }
        const auto &ins=*op.ins;
        const auto *ops=op.operands.data();
        if (((ins.address_width!=64 && !counter_branch(ins)) || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) &&
            (unix_abi || !thread_load(s,ins,ops))) return Route::Reject;
        if ((ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) && (unix_abi || !atomic_update(s,ins,ops))) return Route::Reject;
        s.off+=ins.length;
        if (s.scratch && !scratch_use(s,ins,ops)) {
            input_conflict=true;
            return Route::Reject;
        }
        const auto category=ins.meta.category;
        if (!unix_abi && category!=ZYDIS_CATEGORY_CALL && category!=ZYDIS_CATEGORY_UNCOND_BR)
            s.imports.step(image,base+s.off-ins.length,ins,ops);
        // As for register inputs, Win64 preserves XMM6..XMM15.
        if (category==ZYDIS_CATEGORY_CALL) stack_values.live&=~0x3fu;
        // A loop over an argument's home often ends at another
        // address in the same frame. Compare exact coordinates only
        // for the immediately following JE/JNE on this linear path.
        const auto prior_equal=frame_equal;
        const auto prior_scalar=std::exchange(scalar_equal,std::nullopt);
        const auto prior_store=loop_store;
        loop_store=0;
        frame_equal.reset();
        const bool tested_result=testing_result;
        testing_result=false;
        if (s.copies && ins.mnemonic==ZYDIS_MNEMONIC_TEST && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].size==64 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ops[1].reg.value) {
            const auto reg=gpr_number(ops[0].reg.value);
            testing_result=reg>=0 && (s.copies&(1u<<reg));
        }
        if (!unix_abi && ins.mnemonic==ZYDIS_MNEMONIC_CMP && ins.operand_count_visible==2 &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].size==64 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].size==64) {
            const auto a=stack_base(s,ops[0].reg.value),b=stack_base(s,ops[1].reg.value);
            if (a!=no_stack && b!=no_stack && !s.bounded(gpr_number(ops[0].reg.value)) &&
                !s.bounded(gpr_number(ops[1].reg.value))) frame_equal=a==b;
            else if (cursor.ip && !depth && !layout && !extended && stack_bytes && cursor.id>=0 &&
                ((a==no_stack && cursor.id==gpr_number(ops[1].reg.value)) ||
                 (b==no_stack && cursor.id==gpr_number(ops[0].reg.value)))) {
                const auto &entry=arrivals.active->value;
                const auto id=cursor.id;
                if (!entry.bounded(id) && !s.bounded(id) && entry.stack[4]==s.stack[4] &&
                    entry.stack[id]!=no_stack && entry.stack[id]<cursor.offset &&
                    s.stack[id]==cursor.offset && cursor.offset<0) loop_store=cursor.ip;
            }
        }
        if (!unix_abi && !frame_equal &&
            (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP)) {
            // A helper's local zero is confined to this straight line.
            // At the root only an adjacent conditional can defer an arm.
            if ((depth || guarding) && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto zero=numbers.operand(ops[0]),mask=fixed_width::low(ops[0].size);
                if (depth && zero==mask) frame_equal=s.facts.equal(ins,ops,true);
                if (guarding) {
                    scalar_equal=s.facts.equal(ins,ops,zero==mask);
                    // TEST can also select a subset. A one bit is
                    // impossible only when at least one operand is
                    // known zero at each tested position.
                    if (ins.mnemonic==ZYDIS_MNEMONIC_TEST && ins.operand_count_visible==2 &&
                        (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE || ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) &&
                        ((zero|numbers.operand(ops[1]))&mask)==mask) scalar_equal=true;
                }
            }
        }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_NOP) call_end=0;
        if (category==ZYDIS_CATEGORY_RET || category==ZYDIS_CATEGORY_COND_BR ||
            category==ZYDIS_CATEGORY_UNCOND_BR || category==ZYDIS_CATEGORY_CALL)
            entry_prefix=cutoff_prefix=false;
        // A full-width shift or mask can also force the upper
        // dword to zero. Use the local bits at the transfer only,
        // without splitting states at unrelated control-flow joins.
        if ((category==ZYDIS_CATEGORY_RET || category==ZYDIS_CATEGORY_CALL) &&
            !depth && !unix_abi && !layout && !extended && !(s.narrow_values&1u) && !(s.facts.literal&1u) &&
            (numbers.registers[0].zero>>32)==UINT32_MAX && !s.values[0].origin &&
            !s.call_results[0] && !s.aliases[0]) {
            s.narrow_values|=1u;
            derived_width=true;
        }
        if (category==ZYDIS_CATEGORY_RET) {
            if (s.extra_xmm.returned()) {
                unsupported_vectors=input_conflict=true;
                return Route::Reject;
            }
            if (s.exceptional || ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_count_visible ||
                ins.operand_width!=64 || s.stack[4] || s.bounded(4)) return Route::Reject;
            retain_alternatives(s);
            if (!unix_abi && s.stack[0]!=no_stack && s.stack[0]>=8) {
                defer(s);
                input_conflict=true;
            }
            const auto v=s.values[0];
            inherited_result|=v.origin && (v.bytes&1u);
            inherited_bytes|=v.origin && v.bytes;
            returns_call_result|=(s.call_results[0]&1u)!=0;
            // A byte or word copied into EAX can carry stale upper
            // bytes of a nonvolatile register. Treat this exit as open,
            // never as a use, a return-width proof or an alias proof.
            if (!depth && !unix_abi && !layout && !extended && !leaf_only &&
                v.origin && (nonvolatile&(1u<<(v.origin-1))) && (v.bytes==0x0e || v.bytes==0x0c) &&
                (s.narrow_values&1u) && !s.call_results[0] && !pointer_origins(s,0)) {
                partial_rax_exit=true;
                return Route::Reject;
            }
            if (s.swap_exit && v.origin>1 && !reads[v.origin-1] && !layout) {
                frontier|=1u<<(v.origin-1);
                incomplete=true;
            } else if (v.origin>1 && !observe(v,255)) return Route::Reject;
            // Returning with the incoming RAX untouched cannot echo
            // an arbitrary hidden destination supplied in RCX or RDX.
            // Check a single normal path, before merging exit effects.
            if (!depth && !unix_abi && v.origin==1 && v.bytes==255 && !s.call_results[0] &&
                !s.stored && !s.forwarded_stores && !s.passed_addresses && !s.after_self_call)
                unchanged_rax_exit=true;
            // A scalar return can be as narrow as AL. Stale upper
            // bytes in a wider copy alone cannot imply an argument.
            if (!unix_abi && !layout && v.origin>1 && v.bytes && !(v.bytes&1))
                high_reads|=1u<<(v.origin-1);
            const auto returned=pointer_origins(s,0);
            returned_inputs|=returned;
            const unsigned separate=(s.copies&1) ? s.separate : 0;
            const auto output=result_candidates((s.stored|s.forwarded_stores)&returned&~separate);
            if (output) return_storage=true;
            output_echo&=std::has_single_bit(returned) && !s.call_results[0] ? output : 0u;
            if (s.call_results[0]) {
                uncertain_return=true;
                possible_returns|=s.call_results[0]&initial_args;
                indirect_return_storage|=result_candidates(s.stored&(unix_abi ? s.passed_addresses : s.call_results[0]));
            }
            if (!returned && !s.call_results[0])
                field_exits|=s.field_result&s.stored&~s.passed_addresses;
            // A fixed 64-bit return, including a negative status,
            // cannot echo an arbitrary hidden destination. Require
            // a path with no writes or escapes of input pointers.
            if ((s.facts.literal&1u) && !returned && !s.call_results[0] && !v.origin &&
                !s.stored && !s.forwarded_stores && !s.passed_addresses)
                literal_exit=true;
            wide_exit|=!(s.narrow_values&1u) || returned || s.call_results[0];
            if (s.narrow_values&1u) {
                narrow_exit=true;
                // Keep the return and the absence of an escaped
                // destination on the same path. An unrelated arm may
                // return an unchanged argument or call a helper.
                if (!returned && !v.origin && !s.call_results[0] &&
                    !s.stored && !s.forwarded_stores && !s.passed_addresses)
                    independent_scalar_exit=true;
            }
            if (v.origin>1 && v.bytes==255) {
                return_entry_pointer=true;
                indirect_return_storage|=result_candidates(s.passed_addresses&(1u<<(v.origin-1)));
            }
            independent_return|=!s.after_self_call;
            exit_seen=normal_exit=true;
            return Route::Done;
        }
        if (category==ZYDIS_CATEGORY_COND_BR || category==ZYDIS_CATEGORY_UNCOND_BR || category==ZYDIS_CATEGORY_CALL) {
            next.kept=0;
            cursor={};
            const bool conditional=category==ZYDIS_CATEGORY_COND_BR;
            if (ins.operand_count_visible!=1 ||
                (category==ZYDIS_CATEGORY_UNCOND_BR && ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return Route::Reject;
            if (conditional) {
                if (counter_branch(ins)) {
                    if (!update(s,ins,ops,numbers)) return Route::Reject;
                } else if (!visible_data(ins) || !flags(s,ins)) return Route::Reject;
            }
            const auto &dest=ops[0];
            if (category!=ZYDIS_CATEGORY_CALL && dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative) {
                const auto at=std::int64_t(s.off)+dest.imm.value.s;
                if (at>=0 && static_cast<std::uint64_t>(at)<bytes.size()) {
                    const bool known=prior_equal &&
                        (ins.mnemonic==ZYDIS_MNEMONIC_JZ || ins.mnemonic==ZYDIS_MNEMONIC_JNZ);
                    if (known && *prior_equal!=(ins.mnemonic==ZYDIS_MNEMONIC_JZ)) return Route::Fall;
                    if (ins.mnemonic==ZYDIS_MNEMONIC_JNBE && at>s.off && !bypassed &&
                        variable_frame(s) && checked_increase(origin,index,numbers)) {
                        bypassed=true;
                        s.off=static_cast<unsigned>(at);
                        if (graph->blocks[graph->owner[index]].taken==FunctionCFG::absent)
                            return missing(s) ? Route::Done : Route::Reject;
                        return Route::Taken;
                    }
                    auto branch=s;
                    branch.off=static_cast<unsigned>(at);
                    if (prior_store && !known && at==origin && ins.mnemonic==ZYDIS_MNEMONIC_JNZ)
                        branch.repeated_store=prior_store;
                    if (tested_result && (ins.mnemonic==ZYDIS_MNEMONIC_JZ || ins.mnemonic==ZYDIS_MNEMONIC_JNZ)) {
                        // On the null path no exact copy of this result
                        // can be a returned storage address. A 32-bit
                        // test is insufficient for a 64-bit pointer.
                        auto &empty=ins.mnemonic==ZYDIS_MNEMONIC_JZ ? branch : s;
                        for (unsigned i=0;i<16;++i) if (empty.copies&(1u<<i))
                            empty.aliases[i]=empty.call_results[i]=0;
                        empty.copies=empty.separate=0;
                    }
                    const auto &block=graph->blocks[graph->owner[index]];
                    const auto target=block.taken==FunctionCFG::absent ? FunctionCFG::absent :
                        graph->blocks[block.taken].first;
                    if (index!=block.last) return Route::Reject;
                    bool taken=false;
                    if (prior_scalar && block.split() && block.taken!=block.fall &&
                        (ins.mnemonic==ZYDIS_MNEMONIC_JZ || ins.mnemonic==ZYDIS_MNEMONIC_JNZ)) {
                        const bool selects=*prior_scalar==(ins.mnemonic==ZYDIS_MNEMONIC_JZ);
                        const auto other=selects ? graph->blocks[block.fall].first : target;
                        const auto &held=selects ? s : branch;
                        if (graph->instructions[other].ip==base+held.off && arrivals.rows.size()<capacity()) {
                            delayed.emplace_back(other,held);
                            if (!selects) return Route::Fall;
                            taken=true;
                        }
                    }
                    if (!arrive(target,branch)) return Route::Reject;
                    if (!conditional || known || taken) return Route::Done;
                    return Route::Fall;
                }
                if (at>=0 && static_cast<std::uint64_t>(at)<extent) {
                    undecoded(s,true);
                    if (!conditional) return Route::Done;
                    return Route::Fall;
                }
            }
            if (conditional) {
                auto branch=s;
                if ((leaf_only && dest.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) || branch.stack[4] || branch.bounded(4) ||
                    !transfer(branch,ins,ops,true)) undecoded(branch);
                return Route::Fall;
            }
            const bool tail=category==ZYDIS_CATEGORY_UNCOND_BR;
            const bool indirect_tail=tail && dest.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE;
            if (indirect_tail) {
                if (local_dispatch(s,index)) return inconsistent_decode ? Route::Reject : Route::Done;
                // A computed jump can reach a local arm that was not
                // part of the ordinary prefix. Keep direct object tails
                // equivalent whether loaded here or in a preceding move.
                if (dest.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const int id=gpr_number(dest.reg.value);
                    computed_exit|=id<0 || ((!s.values[id].origin || s.values[id].bytes!=255) &&
                        (!((s.member|s.imports.live)&(1u<<id)) || s.stack[4] || s.bounded(4)));
                } else if (dest.type==ZYDIS_OPERAND_TYPE_MEMORY)
                    computed_exit|=dest.mem.index!=ZYDIS_REGISTER_NONE;
            }
            if (leaf_only && (!tail || indirect_tail)) {
                unknown_jump|=indirect_tail;
                return Route::Reject;
            }
            if (!tail && !origin && stack_allocation(s,ins,consumed)) {
                s.imports.call(false);
                numbers={};
                return Route::Fall;
            }
            // A verified probe preserves the input bank and exact
            // register copies of its amount. Track each until its
            // next write or a change in the stack pointer.
            if (!tail && (numbers.registers[0].zero&15)==15 && variable_frame(s) &&
                ins.raw.imm[0].is_relative && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                ins.operand_width==64 && s.stack[0]==no_stack && (s.stack[4]+8)%16==0) {
                const auto target=std::int64_t(base)+s.off+ins.raw.imm[0].value.s;
                if (target>0 && target<=UINT32_MAX && (target<base || target>=std::int64_t(base)+extent) &&
                    verified_stack_descent(image,static_cast<U32>(target))) {
                    if (!read(s,ZYDIS_REGISTER_RAX,64)) return Route::Reject;
                    numbers.check(s.off-ins.length);
                    s.imports.call(false);
                    s.flags=ZYDIS_CPUFLAG_DF;
                    return Route::Fall;
                }
            }
            next.stop=next.fixed_import=false;
            if (!transfer(s,ins,ops,tail,&next,numbers.reloaded)) {
                unknown_jump|=indirect_tail;
                return Route::Reject;
            }
            if (indirect_tail && !next.fixed_import) unknown_jump=true;
            uses_fixed_import|=next.fixed_import;
            if (tail || next.stop) return Route::Done;
            s.imports.call(next.fixed_import);
            if (!depth && !unix_abi && !layout && !extended && !possible_handler && !cleanups &&
                !shared_lifetime && !leaf_only && bytes.size()==extent &&
                (s.off==extent || bytes[s.off]==0xcc ||
                 (extent-s.off<=8 && std::all_of(bytes.begin()+s.off,bytes.end(),
                     [](auto b){return b==0x90 || b==0xcc;}))) &&
                dest.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dest.imm.is_relative) {
                // A boundary or breakpoint is only a candidate.
                // Require independent proof of no fall-through.
                const auto to=std::int64_t(base)+s.off+dest.imm.value.s;
                if (to>0 && to<=UINT32_MAX &&
                    NoReturnCalls(image).stops(base+s.off-ins.length,static_cast<U32>(to))) {
                    exit_seen=true;
                    return Route::Done;
                }
            }
            s.facts.retain(nonvolatile);
            call_end=s.off;
            fixed_import=next.fixed_import;
            uses_fixed_import|=fixed_import;
            numbers={};
            return Route::Fall;
        }
        if (category==ZYDIS_CATEGORY_INTERRUPT && depth<=1 && !unix_abi && !layout && !extended &&
            !leaf_only && !shared_lifetime && windows_fastfail(ins,image.pe.subsystem)) {
            if (depth && !budget.check_child_stop) {
                deferred_stop=true;
                return Route::Reject;
            }
            // The Windows termination code comes from ECX. A stop
            // on this arm does not imply a return on any other arm.
            if (!read(s,ZYDIS_REGISTER_ECX,32)) return Route::Reject;
            if (!depth) exit_seen=true;
            return Route::Done;
        }
        if (category==ZYDIS_CATEGORY_INTERRUPT || category==ZYDIS_CATEGORY_SYSCALL ||
            category==ZYDIS_CATEGORY_SYSRET || category==ZYDIS_CATEGORY_SYSTEM || category==ZYDIS_CATEGORY_SGX ||
            category==ZYDIS_CATEGORY_VTX || terminal_instruction(ins,image.pe.subsystem)) return Route::Reject;
        if (address_hint(ins)) {
            entry_prefix&=ins.mnemonic==ZYDIS_MNEMONIC_NOP;
            cutoff_prefix&=ins.mnemonic==ZYDIS_MNEMONIC_NOP;
            if (cutoff_prefix && ++prefix_steps>16) cutoff_prefix=false;
        } else {
            unsigned cutoff_step=0;
            if (cutoff_prefix && ++prefix_steps<=16) {
                const auto push=ins.mnemonic==ZYDIS_MNEMONIC_PUSH;
                const auto src=push && ins.operand_count_visible==1 &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                    gpr_number(ops[0].reg.value) : -1;
                bool save=push && ins.operand_width==64 && ins.operand_count_visible==1 &&
                    src>=0 && src!=4 && (nonvolatile&(1u<<src)) && s.stack[4]!=no_stack &&
                    s.values[src].origin==src+1 && s.values[src].bytes==255;
                unsigned implicit_stack=0;
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &op=ops[i];
                    if (op.type==ZYDIS_OPERAND_TYPE_MEMORY && save &&
                        i>=ins.operand_count_visible && op.size==64 &&
                        op.mem.base==ZYDIS_REGISTER_RSP && op.mem.index==ZYDIS_REGISTER_NONE &&
                        op.actions==ZYDIS_OPERAND_ACTION_WRITE) ++implicit_stack;
                    else if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER &&
                             op.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) cutoff_prefix=false;
                }
                cutoff_prefix&=!push || (save && implicit_stack==1);
                if (cutoff_prefix && category!=ZYDIS_CATEGORY_CMOV && ins.mnemonic!=ZYDIS_MNEMONIC_XCHG &&
                    !zero(ins,ops) && !full_mask(ins,ops))
                    for (unsigned i=0;i<ins.operand_count_visible;++i) {
                        const auto &op=ops[i];
                        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER || op.size!=32 ||
                            !(op.actions&ZYDIS_OPERAND_ACTION_READ) ||
                            (op.actions&ZYDIS_OPERAND_ACTION_CONDREAD)) continue;
                        const auto reg=gpr_number(op.reg.value);
                        if (reg>=0 && (initial_args&(1u<<reg)) &&
                            s.values[reg].origin==reg+1 && (s.values[reg].bytes&15)==15)
                            cutoff_step|=1u<<reg;
                    }
            } else cutoff_prefix=false;
            if (entry_prefix && !depth && unix_abi && !layout) {
                for (unsigned i=0;i<ins.operand_count;++i)
                    if (ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER &&
                        ops[i].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) entry_prefix=false;
            }
            take_entry_reads=entry_prefix && !depth && unix_abi && !layout;
            step_read32=0;
            if (next.kept && next.consume(s,ins,ops)) has_lane_copies=true;
            stack_scalars.load=0;
            const auto accepted=update(s,ins,ops,numbers);
            take_entry_reads=false;
            if (!accepted) return Route::Reject;
            if (stack_scalars.load || stack_values.live) stack_scalars.consume(stack_values,ins,ops);
            entry_read32|=step_read32;
            cutoff_read32|=cutoff_step;
        }
        return Route::Fall;
    }
    bool boundary(const Trace &trace) {
        const auto &s=trace.state;
        const auto call_end=trace.call_end;
        const auto fixed_import=trace.fixed_import;
        if (s.off<bytes.size()) return missing(s);
        if (bytes.size()==extent) {
            // A returning call may be followed by alignment at the end
            // of a runtime entry. Do not infer a return or a new edge.
            if (unix_abi || !call_end) return false;
            if (!shared_lifetime) {
                // A fixed import followed by alignment can end one arm
                // of a Win64 function. Its continuation remains open.
                // Validate the gap once, after walking all other arms.
                if (depth || layout || extended || leaf_only || possible_handler || cleanups ||
                    !fixed_import || call_end==s.off || s.exceptional) return false;
                padded_fallthrough=true;
                for (auto alias:s.aliases) frontier|=alias;
                for (const auto &save:s.saved) frontier|=save.inputs;
            }
            retain_live_inputs(s);
            return true;
        }
        undecoded(s,true);
        return true;
    }
    bool finish(Trace &trace,Route end) {
        if (end==Route::Done) return true;
        if (end==Route::Fall && boundary(trace)) return true;
        if (inconsistent_decode) return false;
        incomplete=uncertain_flow=rejected_flow=true;
        frontier|=initial_args;
        return true;
    }
    bool project() {
        if (!remaining || (!budget.instructions && !refine)) return cutoff(initial);
        if (bytes.size()>UINT32_MAX-base) return false;
        const FlowRange range{base,base+U32(bytes.size())};
        const auto tables=depth<=1 && !unix_abi && (!leaf_only || !depth) && extent==bytes.size() &&
            (refine || leaf_only || local_tables) ? 4u : 0u;
        const auto credit=refine ? remaining : std::min(remaining,budget.instructions);
        const auto kind=!tables && !cleanups ? LocalBody::Branches :
            depth ? LocalBody::Nested : LocalBody::Direct;
        body=AbiBody::read(image,range,credit,kind,tables,cleanups);
        pending_rows=unsigned(body->ops.size());
        if (!body->graph) {
            budget.rows(std::max(1u,pending_rows));
            return false;
        }
        // One unit covers one physical boundary and one transfer.
        // Pay for discovery before exploring any helper. Every visit
        // consumes one prepared unit, including cache hits and loops.
        budget.rows(pending_rows);
        graph=&*body->graph;
        member_tails=!depth && !unix_abi && !layout && std::ranges::any_of(graph->instructions,
            [](const auto &row){return row.flow==Flow::IndirectJump;});
        points.resize(pending_rows);
        const auto start=graph->index_at(base);
        const auto ok=start!=FunctionCFG::absent && arrive(start,initial) && arrivals.project(*graph,*this);
        remaining-=std::min(remaining,pending_rows);
        return ok && !inconsistent_decode;
    }

    bool reconcile(CallInputs &result) const {
        if (!layout) return true;
        unsigned match=0;
        CallInputs chosen;
        std::optional<CallInputs> exact_prefix;
        std::optional<CallInputs> shortest;
        for (unsigned object=0;object<=unsigned(layout->optional_object);++object) {
            auto candidate=result;
            const auto count=layout->count+object;
            if (count>slots.size() || count<result.count) continue;
            unsigned i=0;
            for (;i<count;++i) {
                const auto width=object && !i ? 64 : layout->bits[i-object];
                const auto observed=result.bits[i];
                const auto reg=1u<<slots[i];
                const bool promoted=width && width<32 && observed==32;
                if (width && width<16 && (high_reads&reg)) break;
                if (width ? (observed>width && !promoted) : !observed) break;
                if (width && observed!=width) candidate.required|=1u<<i;
                candidate.bits[i]=std::max(observed,width);
                if ((high_reads&~low_reads)&reg) {
                    // A high-byte read can use an encoded word or larger
                    // value only when the caller supplies that whole value.
                    if (width<16) break;
                    candidate.required|=1u<<i;
                }
            }
            if (i!=count) continue;
            ++match;
            candidate.count=count;
            candidate.unresolved=0;
            candidate.encoded=true;
            chosen=candidate;
            if (!shortest) shortest=candidate;
            if (count && count==result.count && std::all_of(result.bits.begin(),result.bits.begin()+count,
                                                            [](auto width){return width!=0;})) exact_prefix=candidate;
        }
        if (!match) return false;
        if (match==1) {
            result=chosen;
            // An optional receiver can put the last explicit argument in
            // the stack even though all the nonmember inputs fit in GPRs.
            if (layout->optional_object && layout->count==slots.size()) result.corroborate=true;
        } else if (exact_prefix || (result.resolved && result.count) ||
                   (!depth && !unix_abi && result.count && !input_conflict && !indirect_return_storage &&
                    !return_storage && !shared_lifetime && shortest->count<slots.size() &&
                    shortest->required && !high_reads && !leaf_only)) {
            // A closed body may leave trailing declared arguments unread.
            // The call still has to define those positions and rule out the
            // extra position of the other candidate.
            result=exact_prefix ? *exact_prefix : *shortest;
            result.corroborate=true;
            // The wider candidate remains relevant if any unobserved entry
            // bytes survive a return or an opaque part of the body.
            const auto extra=1u<<slots[result.count];
            result.alternatives=((surviving_inputs|frontier)&extra)!=0;
        }
        else {
            // The enclosing name can be a namespace, a static class member,
            // or an instance method. Keep both layouts possible.
            for (unsigned i=result.count;i<layout->count+1 && i<slots.size();++i) result.unresolved|=1u<<i;
            result.resolved=false;
        }
        return true;
    }

    CallInputs scalar_layout(const CallInputs &integer,unsigned observed) const {
        if (shared_lifetime && extended) return {};
        if ((pending_vectors&~scalar_vectors) || (!extended && (scalar_vectors&~typed_vectors))) return {};
        const auto *declaration=extended ? extended : layout;
        // Keep an unencoded integer prefix available as partial evidence.
        // A mixed declaration cannot be shortened into a GPR-only call.
        const auto fallback=extended || scalar_vectors ? CallInputs{} : integer;
        if (layout && (!scalar_stack() || !stack_bytes || input_conflict ||
                       integer.bits[0]!=64 || high_reads)) return fallback;
        // An open exit or a possible return pointer leaves only physical
        // evidence. A missing register needs a caller-side definition
        // matching the shifted declaration even for that display.
        const bool forwarded=inherited_stack && direct_tail && !unverified_tail && !input_conflict &&
            !incomplete && !stack_overwrite && !stack_argument_address && !written_slots;
        const bool partial=return_storage || indirect_return_storage || open_tail || (direct_tail && !forwarded) ||
                           bounded_callee || uncertain_flow;
        if (partial && !layout) return fallback;
        const auto positions=layout && std::popcount(observed)>=3 ? 15u : observed|scalar_vectors;
        if (!positions || (observed&scalar_vectors) || (positions&(positions+1)) ||
            (stack_bytes && positions!=15) || (!normal_exit && !forwarded) || unknown_jump || self_call ||
            stack_argument_address || (high_reads&~low_reads)) return fallback;
        if (scalar_vectors && (input_conflict || (!declaration && (integer.unresolved&scalar_vectors)))) return {};
        auto result=integer;
        result.count=std::bit_width(positions);
        result.unresolved=0;
        result.vectors=static_cast<std::uint8_t>(scalar_vectors);
        if (!stack_bytes.layout(result.stack)) return fallback;
        const unsigned total=result.count+stack_bytes.slots();
        // Ordinary nested names need not distinguish a static method from
        // a nonstatic one. Select the shift by the actual positions, then
        // require agreement on the class and width of every scalar.
        const unsigned object=declaration && declaration->optional_object && total==declaration->count+1;
        if (declaration && (declaration->count+object!=total ||
            (((declaration->floating<<object)&15)!=scalar_vectors))) return fallback;
        for (unsigned i=0;i<total;++i) {
            const auto declared=!declaration ? 0u : (object && !i ? 64u : declaration->bits[i-object]);
            if (scalar_vectors&(1u<<i)) {
                const auto bits=scalar_reads[i] ? scalar_reads[i] : declared;
                if (!bits || (declared && declared!=bits)) return {};
                result.bits[i]=bits;
            } else {
                const auto bits=i<4 ? result.bits[i] : result.stack[i-4];
                if (!bits && !declared) return fallback;
                if (declared && ((bits>declared && !(declared<32 && bits==32)) ||
                                 (i>=4 && bits<declared))) return fallback;
                if (i>=4 && declared && bits>declared)
                    result.promoted_stack[i-4]=static_cast<std::uint8_t>(declared);
                if (layout && i<4 && bits<declared) {
                    result.bits[i]=declared;
                    result.required|=1u<<i;
                }
            }
        }
        result.resolved=!input_conflict && !partial;
        result.corroborate=layout!=nullptr;
        return result;
    }

    // A read after passing a frame address may see a helper's write.
    // For a register-only trial, every position must already have an
    // independent consumer. A wider reload needs the original full
    // register separately forwarded before it can supply that width.
    WinCallTrial home_trial(const CallInputs &integer,unsigned observed) const {
        if (depth || unix_abi || layout || extended || !normal_exit || input_conflict ||
            uncertain_flow || bounded_callee || self_call || unknown_jump || padded_fallthrough ||
            open_tail || direct_tail || return_storage || indirect_return_storage ||
            leaf_only || stack_argument_address || shared_lifetime || written_slots ||
            scalar_vectors || pending_vectors || (high_reads&~low_reads) || integer.unresolved ||
            integer.count<2 || observed!=(1u<<integer.count)-1 || (require_home&~observed)) return {};
        WinCallTrial trial;
        for (unsigned i=0;i<integer.count;++i) {
            auto width=integer.bits[i];
            if (exposed_reads[i]>width) {
                if (exposed_reads[i]!=64 || !(forwarded64&~conditional_inputs&(1u<<win[i]))) return {};
                width=64;
            }
            trial.bits[i]=static_cast<std::uint8_t>(width);
        }
        trial.peers=true;
        return trial;
    }

    // A clean, zero-extended return precludes echoing an arbitrary
    // result pointer. Keep this conclusion local to a complete physical
    // bank when a different path reaches a direct tail or a work limit.
    bool partial_result_trial() const {
        if (!indirect_return_storage || !independent_scalar_exit || return_storage ||
            (returned_inputs&indirect_return_storage) || rejected_flow || unknown_jump ||
            direct_tail || self_call || layout || extended || shared_lifetime || possible_handler ||
            written_slots || stack_overwrite || require_home || scratch_homes ||
            (scalar_vectors&~typed_vectors)) return false;
        // Repeated visits to the same destination can stop at different
        // instructions. Every visit must be clean, one must reach RET.
        return open_tail ? bounded_tails && tail_return && stack_tail && stack_tail!=UINT32_MAX :
                           exhausted && uncertain_flow;
    }

    // An open child or a tail transfer cannot erase a physical input
    // already read on a verified path. Retain a trial separately from
    // the normal summary. Never pass it to nested probes as a signature.
    WinCallTrial scalar_trial(const CallInputs &integer,unsigned observed) const {
        if (input_conflict || inconsistent_decode || stack_argument_address || return_storage ||
            (high_reads&~low_reads) || (observed&scalar_vectors) || (pending_vectors&~scalar_vectors) ||
            (!stack_bytes && !scalar_vectors && !extended)) return {};
        // A complete/base constructor pair has no hidden aggregate
        // return. A possible VTT could still shift the arguments. Use
        // only the fully observed bank and consecutive stack reads,
        // matching every declared width and every local setter.
        // With only scalar parameters after this, a VTT would shift
        // the very first scalar to XMM2. Require every declared low
        // lane from XMM1 onward, a full receiver write and no other
        // input. An independent local submission must match the bank.
        const bool scalar_ctor=shared_lifetime && extended && !extended->unknown_return &&
            !extended->optional_object && extended->count>=2 && extended->count<=4 &&
            extended->floating==(1u<<extended->count)-2u && scalar_vectors==extended->floating &&
            observed==1 && reads[win[0]]==64 && (direct_stores&(1u<<win[0])) &&
            !integer.unresolved && !incomplete && !possible_handler && !self_call &&
            !stack_bytes && !stack_overwrite && !written_slots && !scratch_homes && !require_home &&
            !reused_homes && !indirect_return_storage && !return_entry_pointer && !returned_inputs;
        if (shared_lifetime && !scalar_ctor && (!extended || extended->unknown_return || extended->optional_object ||
            !stack_bytes || (observed|scalar_vectors)!=15 || (scalar_vectors&~typed_vectors) ||
            written_slots || stack_overwrite || require_home || scratch_homes ||
            (indirect_return_storage&~(1u<<win[0])))) return {};
        // Return storage can shift every argument by one. A literal
        // return cannot disambiguate reused incoming slots when the
        // frame has also been shared with an opaque helper.
        const bool independent=unchanged_rax_exit || (!layout && !extended &&
            (independent_scalar_exit || (!returned_inputs && !return_entry_pointer)) &&
            (narrow_exit || (literal_exit && (!written_slots || !shared_stack)) ||
             !(indirect_return_storage&~field_exits)));
        const bool partial_result=partial_result_trial();
        if (indirect_return_storage && !shared_lifetime && !partial_result &&
            (!independent || uncertain_flow || unknown_jump || open_tail || !normal_exit || direct_tail)) return {};
        const bool partial=uncertain_flow || !normal_exit || direct_tail || open_tail ||
                           unknown_jump || self_call || bounded_callee;
        if (shared_lifetime && partial) return {};
        // An incomplete edge can leave the register bank open.
        // Retain only a candidate backed by a normal return and
        // typed scalar consumers. Separate callers must agree, and
        // the selected site still needs its own precision checks.
        const bool open_float=partial && !stack_bytes && (uncertain_flow || bounded_callee);
        if (partial && (leaf_only || (!stack_bytes && (!normal_exit || unknown_jump || self_call)))) return {};
        // A bounded named body needs the same independent XMM reads
        // as an anonymous one. The declaration may check their ordinals
        // and widths, but cannot supply a missing observation.
        const bool named_float=open_float && extended && exhausted && !rejected_flow &&
            !possible_handler && !open_tail && !direct_tail && !require_home && !scratch_homes &&
            (independent_scalar_exit || unchanged_rax_exit);
        if (open_float && (!scalar_vectors || (scalar_vectors&~typed_vectors) ||
            (indirect_return_storage && !partial_result) || (extended && !named_float) ||
            layout || !observed || written_slots)) return {};
        auto occupied=observed|scalar_vectors;
        // A named scalar can be unused (for example, only its type
        // distinguishes overloads). Allow a trailing scalar only if the
        // physical caller actually writes the correct XMM width.
        const unsigned trailing=extended && !stack_bytes && !partial && extended->count<=4 &&
            extended->count>=2 && observed && !incomplete && !indirect_return_storage &&
            occupied==((1u<<(extended->count-1))-1) ?
            extended->floating&(1u<<(extended->count-1)) : 0u;
        occupied|=trailing;
        const auto count=stack_bytes ? 4u : static_cast<unsigned>(std::bit_width(occupied));
        // Reading an incoming stack argument fixes the ordinal of
        // every preceding position. A wrapper may pass all four GPRs
        // on to opaque calls. An optimized callee may also leave holes
        // between its own reads. Keep these as physical trials only:
        // every gap needs a fresh local setter and a matching peer.
        const bool stack_group=stack_bytes && !layout && !extended && !partial && !written_slots &&
            !stack_overwrite && !require_home && !scratch_homes && !indirect_return_storage;
        const bool forwarded_bank=!occupied && stack_group && integer.unresolved==15;
        if (!occupied && !forwarded_bank) return {};
        const auto missing=((1u<<count)-1)&~occupied;
        const bool full_trial=partial_result || partial_rax_exit || addressed_slots || reused_homes || padded_fallthrough;
        if (full_trial && missing) return {};
        const bool caller_gap=stack_group && std::popcount(occupied)>=2 && (missing&~integer.unresolved);
        // A contiguous stack suffix can disambiguate a named receiver
        // shift, including when a register is only forwarded or unused.
        // Every hole still requires a fresh definition in the right bank.
        const bool named_gap=missing && extended && stack_bytes && !partial && std::popcount(occupied)>=2;
        if (missing && !named_gap && !caller_gap && (layout || extended || (missing&~integer.unresolved))) return {};
        WinCallTrial candidate;
        candidate.site_only=scalar_ctor;
        candidate.peers=full_trial || (partial && stack_bytes) || open_float || caller_gap || forwarded_bank;
        candidate.vectors=static_cast<std::uint8_t>(scalar_vectors|trailing);
        if (!extended) candidate.typed_setup=static_cast<std::uint8_t>(scalar_vectors&~typed_vectors);
        if (!stack_bytes.layout(candidate.stack)) return {};
        const unsigned total=count+stack_bytes.slots();
        const auto *decl=extended ? extended : layout;
        const unsigned receiver=decl && decl->optional_object && total==decl->count+1;
        if (named_gap) candidate.vectors|=static_cast<std::uint8_t>((decl->floating<<receiver)&missing);
        if (decl && (decl->count+receiver!=total || ((decl->floating<<receiver)&15)!=candidate.vectors)) return {};
        const bool require_bank=shared_lifetime || full_trial || named_float;
        candidate.required=static_cast<std::uint8_t>(require_bank ? observed : missing&~candidate.vectors);
        if (decl && shared_lifetime && stack_bytes && !missing && !full_trial &&
            !partial && !written_slots && !scalar_vectors && normal_exit)
            candidate.forwardable=static_cast<std::uint8_t>(observed);
        for (unsigned i=0;i<total;++i) {
            const auto declared=decl ? (receiver && !i ? 64u : decl->bits[i-receiver]) : 0u;
            if (i>=4) {
                if (decl && candidate.stack[i-4]!=declared) return {};
                // A high byte gives a width bound, not a complete read.
                if (require_bank && (StackMask::bytes(8*(i-4),candidate.stack[i-4]/8)&~stack_bytes)) return {};
                continue;
            }
            unsigned width=integer.bits[i];
            if (scalar_vectors&(1u<<i)) width=scalar_reads[i];
            if (trailing&(1u<<i)) width=declared;
            if (named_gap && (missing&(1u<<i))) width=declared;
            else if (missing&(1u<<i)) {
                const auto reg=1u<<win[i];
                if ((forwarded64|forwarded32)&reg) width=(forwarded64&reg) ? 64u : 32u;
                else if ((passed_deref&reg) && !partial && !stack_bytes && scalar_vectors &&
                         !(scalar_vectors&~typed_vectors) && !indirect_return_storage && !written_slots)
                    width=64;
                // Keep the old physical trial width and demand the same
                // local definition. The restore can replace a second
                // caller only after all control-flow edges were checked.
                else if ((restored_inputs&~conditional_inputs&reg) && !partial && !layout && !extended &&
                         !require_home)
                    width=64;
                else {
                    if ((!stack_bytes && !(open_float && std::has_single_bit(missing))) ||
                        (!(frontier&reg) && !caller_gap) || leaf_only) return {};
                    candidate.peers=true;
                    width=64;
                }
            }
            if (!width || (decl && width!=declared)) return {};
            if (stack_bytes && (missing&(1u<<i)) && !require_bank && !named_gap &&
                ((forwarded32|forwarded64|restored_inputs)&~conditional_inputs&(1u<<win[i])))
                candidate.relayed|=1u<<i;
            candidate.bits[i]=static_cast<std::uint8_t>(width);
        }
        // A recursive site must not be the sole reason to believe its
        // own arguments. Establish a real non-recursive return and direct
        // consumers of every slot. An open layout still requires an
        // independent caller and the current site's preparation proof.
        // Omitting the recursive flag must never turn a cycle with
        // no independent return into an ordinary caller-backed trial.
        if (self_call && !independent_return) return {};
        candidate.recursive=self_call && normal_exit && stack_bytes &&
            !missing && !scalar_vectors && !unknown_jump && !indirect_return_storage &&
            !layout && !extended && !exhausted;
        // For a closed recursion the body itself gives an independent
        // upper bound. Every entry slot must have a direct consumer, an
        // ordinary return must bypass recursion and all recursive calls
        // must supply the bytes in their own frame. A later, weaker
        // back-edge state cannot supply a missing write.
        if (self_call && stack_bytes && independent_return && !missing && !scalar_vectors &&
            !uncertain_flow && !unknown_jump && !direct_tail && !open_tail && !bounded_callee &&
            !indirect_return_storage && !written_slots && !layout && !extended &&
            !(uncertain_return && !narrow_exit) &&
            self_union.slots()<=total-4) {
            StackMask needed=0;
            for (unsigned i=0;i<total-4;++i)
                needed|=StackMask::bytes(8*i,candidate.stack[i]/8);
            if (!(needed&(~self_supplied|merged_outgoing))) candidate.peers=false;
        }
        return candidate;
    }

    bool closed_dispatches() {
        for (auto pc:body->labels) note_switch_entry(dispatches,pc);
        for (const auto &row:arrivals.rows) note_switch_entry(dispatches,base+row.value.off);
        return close_input_switches(image,dispatches,base,depth!=0);
    }

    // The ordinary walk treats a computed jump as an exit. A retry
    // may prove the table, yet encounter the same open transfer in an
    // arm. Keep only a physical bank independently read by both walks,
    // still conditional on fresh definitions at independent callers.
    bool same_dispatch_inputs(const InputTransfer &before,const WinCallTrial &prior) {
        if (!prior.peers || prior.required || prior.vectors || !before.unknown_jump ||
            !before.dispatches.empty() || dispatches.empty() || inconsistent_decode ||
            input_conflict || return_storage || indirect_return_storage || self_call || stack_argument_address ||
            scalar_vectors || pending_vectors || high_reads || padded_fallthrough || written_slots ||
            unknown_jump || stack_bytes!=before.stack_bytes) return false;
        // A replay can close the table and consume all four register
        // inputs while leaving the return type unresolved. The exact
        // same bank remains evidence at independently checked sites.
        const bool full=prior.bits[3] && !prior.stack[0] && !stack_bytes &&
            !exhausted && !uncertain_flow && !rejected_flow && normal_exit && before.normal_exit &&
            !open_tail && !direct_tail && !possible_handler && !require_home && !scratch_homes &&
            !return_entry_pointer && !returned_inputs && !unchanged_rax_exit;
        // An open suffix is not evidence for a short bank. Both walks
        // must already have a normal return and an open tail.
        if (!full && (!exhausted || !prior.bits[3])) {
            if (!prior.bits[1] || !before.normal_exit || !normal_exit || !before.open_tail || !open_tail ||
                stack_bytes || prior.stack[0] || possible_handler || require_home || scratch_homes ||
                before.returned_inputs!=returned_inputs || return_entry_pointer!=before.return_entry_pointer)
                return false;
        }
        for (unsigned i=0;i<4;++i) {
            const auto id=win[i];
            if (reads[id]!=prior.bits[i] || before.reads[id]!=reads[id] || exposed_reads[i]) return false;
        }
        if (closed_dispatches()) return true;
        // A local spill walk can validate the transfers for this
        // trial even when a global switch cannot be published. Both
        // projections must independently consume the full bank, and
        // the ordinary caller and peer tests still apply.
        return full && switch_call_writes(image,dispatches,"table bounds proven on known paths only",
                                          base,base+extent);
    }

    // A longer window may directly consume a narrow lane of an
    // earlier gap. The caller must still prove the original wider
    // setter. It cannot cover a new position or a change of class.
    bool retains_window_trial(const InputTransfer &before,const WinCallTrial &trial) const {
        if (inconsistent_decode || return_storage || indirect_return_storage || stack_argument_address ||
            (input_conflict && !(observed_before_padding && trial.peers && !trial.required &&
                returned_inputs==before.returned_inputs && uncertain_return==before.uncertain_return &&
                return_entry_pointer==before.return_entry_pointer)) ||
            stack_bytes!=before.stack_bytes || scalar_vectors!=before.scalar_vectors ||
            scalar_reads!=before.scalar_reads) return false;
        for (unsigned i=0;i<4;++i) {
            const auto width=reads[win[i]];
            if (width==before.reads[win[i]]) continue;
            if (!(trial.required&(1u<<i)) || (trial.vectors&(1u<<i)) || !width || width>trial.bits[i]) return false;
        }
        return true;
    }

    // An opaque call may follow a fixed external call that has already
    // clobbered the volatile banks. It cannot on its own establish an
    // empty layout. Require a known terminal import, a closed graph and
    // no live argument reaching any transfer or cleanup.
    bool empty_terminal() const {
        return terminal_import && exit_seen && !normal_exit && !tail_transfer && !self_call &&
            !uncertain_flow && !inconsistent_decode && !input_conflict && !exhausted &&
            !bounded_callee && !padded_fallthrough && !stack_bytes && !written_slots &&
            !stack_argument_address && !shared_stack && !return_storage && !indirect_return_storage &&
            !frontier && !scalar_vectors && !pending_vectors && !deferred_vectors && !has_lane_copies &&
            !require_home && !scratch_homes && !stored_inputs && !returned_inputs &&
            (!possible_handler || (cleanups && cleanup_unwinds)) &&
            std::ranges::none_of(reads,[](unsigned n){return n!=0;});
    }

    HelperRax helper_rax() const {
        // Unlike narrow_exit (one witness), transferring a width
        // to the caller requires every normal return. Refined joins
        // may have kept just one witness to cover several states.
        if (depth!=1 || unix_abi || layout || shared_lifetime || possible_handler ||
            !normal_exit || unknown_jump || inconsistent_decode || bounded_callee ||
            stack_argument_address || return_storage || indirect_return_storage || returned_inputs ||
            extent!=bytes.size() || (changed_rax && (refine || wide_exit || tail_transfer)) ||
            !image.readonly_section(base,extent,true) || !image.loader_unchanged(base,extent))
            return HelperRax::Unknown;
        if (changed_rax) return HelperRax::Narrow;
        if (tail_transfer && (!rax_tail || !NoReturnCalls(image).stops(rax_branch,rax_tail)))
            return HelperRax::Unknown;
        return HelperRax::Unchanged;
    }

    void retain_scalar_uses(InputProbe &prior) const {
        if (!typed_vectors || possible_handler || inconsistent_decode || input_conflict ||
            !normal_exit || uncertain_flow || unknown_jump || direct_tail || open_tail || self_call ||
            stack_argument_address || stack_overwrite || stored_inputs || return_storage ||
            indirect_return_storage || returned_inputs || (high_reads&~low_reads) ||
            ((pending_vectors|scalar_vectors)&~typed_vectors) ||
            (prior.stack_bytes&~stack_bytes) || (stack_bytes && (incomplete || !frame_only))) return;
        for (unsigned i=0;i<4;++i)
            if ((typed_vectors&(1u<<i)) && (reads[slots[i]] || prior.inputs.bits[i])) return;
        // With stack inputs, require an entirely closed walk. The
        // caller must supply every byte before using these reads.
        // Keep GPR reads in the same bank, even if they occur
        // after the first floating operation in the helper.
        prior.stack_bytes|=stack_bytes;
        prior.helper_vectors=static_cast<std::uint8_t>(typed_vectors);
        for (unsigned i=0;i<4;++i)
            prior.helper_bits[i]=static_cast<std::uint8_t>((typed_vectors&(1u<<i)) ? scalar_reads[i] : reads[slots[i]]);
    }

    // Distinguish a uniform output address from incidental reuse of
    // RAX on a single arm. A receiver read before its first write, or a
    // path returning a scalar, contradicts a fresh result destination.
    // This gate affects the site display only. It cannot remove an
    // input or supply a result type to users of the general summary.
    bool output_destination() const {
        return stack_bytes && normal_exit && (output_echo&direct_stores&~prior_contents) &&
            !independent_scalar_exit && !unchanged_rax_exit && !partial_rax_exit &&
            !unknown_jump && !open_tail && !direct_tail && !self_call;
    }

    bool covered_dispatch(const WinCallTrial &trial) const {
        if (!unknown_jump || !computed_exit) return true;
        // Several agreeing callers still cannot rule out an extra
        // position on an undiscovered arm. Require coverage without
        // a caller-specific bound before publishing a candidate.
        constexpr unsigned allowance=16*win64_read_limit;
        unsigned left=allowance;
        auto all=cached_stack_reads(image,base,left);
        if (!all.complete) all=win64_table_reads(image,base,left);
        budget.reviews+=allowance-left;
        if ((!all.complete && (!all.registers_only || trial.stack[0])) ||
            !all.normal || all.conflict || all.returned_storage) return false;
        for (unsigned i=0;i<4;++i) {
            const bool vector=trial.vectors&(1u<<i);
            if (!all.complete && (all.saved_home&(1u<<i)) && (!trial.bits[i] || vector)) return false;
            if ((all.gpr[i] && (vector || std::bit_width(all.gpr[i])*8u>trial.bits[i])) ||
                (all.xmm[i] && (!vector || std::bit_width(all.xmm[i])*32u>trial.bits[i]))) return false;
        }
        for (unsigned i=0;i<trial.stack.size();++i)
            if (std::bit_width(all.bytes[i])*8u>trial.stack[i]) return false;
        return true;
    }

    // A function can return its destination pointer or leave a branch
    // unresolved while still proving specific entry reads. Preserve the
    // ABI positions for a caller with a real frame and matching writes.
    // Do not infer an object/return type or satisfy a nested query here.
    WinCallTrial physical_candidate() const {
        const bool interrupted=!normal_exit && !exhausted && !open_tail && !direct_tail;
        if (!physical_ready || depth || unix_abi || layout || extended || shared_lifetime || leaf_only ||
            output_destination() ||
            (high_reads&~low_reads) || stack_argument_address || reused_homes || scratch_homes ||
            (pending_vectors&~scalar_vectors) || (scalar_vectors&~typed_vectors) ||
            (interrupted && (refine || !budget.dependencies || !rejected_flow || !body || body->malformed ||
                (body->truncated && bytes.size()==extent) || unknown_jump || self_call || scalar_vectors ||
                stack_bytes || require_home || return_storage || indirect_return_storage)) ||
            addressed_slots || padded_fallthrough || stack_overwrite ||
            (written_slots && std::bit_width(written_slots)>stack_bytes.slots())) return {};
        WinCallTrial trial;
        if (!stack_bytes.layout(trial.stack)) return {};
        for (unsigned i=0;i<stack_bytes.slots();++i)
            if (StackMask::bytes(8*i,trial.stack[i]/8)&~stack_bytes) return {};
        unsigned seen=scalar_vectors;
        for (unsigned i=0;i<4;++i) {
            const auto reg=1u<<win[i];
            auto bits=reads[win[i]];
            const bool vector=scalar_vectors&(1u<<i);
            // An untouched bank at an opaque call is not an input.
            // A copy moved to another ABI position, or a pointer to
            // the actual entry copy, is a positive physical witness.
            if (!bits && !(conditional_inputs&reg)) {
                // A copy back to the original slot is evidence only
                // after the incoming value there was actually lost.
                bits=((forwarded64|restored_wide)&reg) ? 64u :
                     ((forwarded32|restored_inputs)&reg) ? 32u : 0u;
                bits=std::max(bits,unsigned(passed_homes[i]));
                if (bits) trial.relayed|=1u<<i;
            }
            if (vector && (bits || !scalar_reads[i])) return {};
            if (bits) seen|=1u<<i;
            trial.bits[i]=static_cast<std::uint8_t>(vector ? scalar_reads[i] : bits);
        }
        if (!(seen&~trial.relayed) || (require_home&~seen)) return {};
        const auto count=stack_bytes ? 4u : unsigned(std::bit_width(seen));
        const auto missing=((1u<<count)-1)&~seen;
        // The next observed position fixes the ordinal of a single
        // missing slot, but only a caller can supply its value.
        if (missing) {
            if (!std::has_single_bit(missing)) return {};
            trial.bits[std::countr_zero(missing)]=64;
        }
        trial.required=static_cast<std::uint8_t>(missing);
        trial.vectors=static_cast<std::uint8_t>(scalar_vectors);
        // Prepaid rows still run after a helper spends the final
        // credit. If local analysis stops before a return, require an
        // independent byte audit of the same bank and the continuation
        // beyond an unsupported local operation. Neither observation
        // supplies a signature or establishes an absent parameter.
        if (interrupted) {
            if (missing || trial.relayed) return {};
            unsigned work=win64_read_limit;
            const auto r=cached_stack_reads(image,base,work);
            budget.reviews+=win64_read_limit-work;
            if (!r.normal || !r.independent_return || r.conflict || r.self_call || r.escaped ||
                r.returned_storage || r.untraced || r.saved_home ||
                ((r.modified&1) && !(r.prior_contents&1) && !r.scalar_result) ||
                std::ranges::any_of(r.bytes,[](auto b){return b!=0;})) return {};
            for (unsigned i=0;i<4;++i)
                if (r.xmm[i] || r.consumed[i] || r.gpr[i]!=(1u<<(trial.bits[i]/8))-1 ||
                    (r.demanded[i]&~r.gpr[i])) return {};
        }
        if (!covered_dispatch(trial)) return {};
        trial.site_only=true;
        return trial;
    }

    // Match the observed storage first. A nested Itanium name can
    // describe a static member or a member with an implicit receiver.
    // The last live stack position fixes the shift. Never infer a
    // receiver merely because the caller left a pointer in RCX.
    bool match_declaration(WinStackUse &use) const {
        if (!extended || !use.count || !use.stack[use.count-1]) return false;
        const auto &decl=*extended;
        const unsigned total=4+use.count;
        const unsigned shift=decl.optional_object && decl.count+1==total;
        if (decl.count+shift!=total || (shift && use.bits[0]!=64)) return false;
        const auto floating=decl.floating<<shift;
        // An omitted result type never authorizes shifting an output
        // pointer into an ordinary argument. Keep only physical uses.
        if (decl.unknown_return && output_destination())
            use.physical=true;
        for (unsigned i=0;i<total;++i) {
            const unsigned bit=1u<<i;
            const auto declared=i<shift ? 64u : decl.bits[i-shift];
            const bool vector=(floating&bit)!=0;
            auto &width=i<4 ? use.bits[i] : use.stack[i-4];
            if (i<4 && (width || (use.vectors&bit)) && vector!=bool(use.vectors&bit)) return false;
            if (i>=4 && !vector && (use.floating&(bit>>4))) return false;
            // An opaque record has one position but no byte or scalar
            // class from its spelling. Require an independent use.
            if (!declared) {
                // Enums and small records can occupy an integer
                // dword. Accept a machine width only if there is
                // both a direct read and a matching submission.
                if (vector || (width!=64 && width!=32)) return false;
                if (width==32) {
                    if (i<4) {
                        if (use.relayed&bit) return false;
                        use.setters|=static_cast<std::uint8_t>(bit);
                    } else use.dword_records|=static_cast<std::uint16_t>(bit>>4);
                }
                continue;
            }
            if (!width) {
                if (use.physical) return false;
                if (i<4) use.setters|=static_cast<std::uint8_t>(bit);
                else use.gaps|=static_cast<std::uint16_t>(bit>>4);
            } else if (vector) {
                if (declared!=width) return false;
            } else if (width>declared && !(width==32 && declared<32)) return false;
            width=static_cast<std::uint8_t>(std::max<unsigned>(declared,width));
        }
        use.declared=true;
        use.vectors=static_cast<std::uint8_t>(floating&15);
        use.floating=static_cast<std::uint16_t>(floating>>4);
        use.untyped=0;
        return true;
    }

    // Keep the uses at function entry separate from an ABI decision.
    // In particular a late failed path, an unused interior argument and
    // a missing scalar type are three different observations. An open
    // summary is never offered to recursive analysis as a prototype.
    WinStackUse stack_use(const WinStackUse &before) {
        if (depth || unix_abi || layout || shared_lifetime || leaf_only ||
            inconsistent_decode || (high_reads&~low_reads) ||
            (written_slots && std::bit_width(written_slots)>stack_bytes.slots()) ||
            (stack_overwrite && !normal_exit)) return {};
        if (!stack_bytes && (!uncertain_flow || stack_overwrite || written_slots || self_call ||
            !(input_conflict || exhausted || rejected_flow || open_tail || direct_tail))) return {};
        WinStackUse use;
        use.discover=!stack_bytes;
        use.count=static_cast<std::uint8_t>(stack_bytes.slots());
        use.vectors=static_cast<std::uint8_t>(scalar_vectors);
        use.untyped=static_cast<std::uint8_t>(scalar_vectors&~typed_vectors);
        use.open=uncertain_flow || !normal_exit || open_tail || direct_tail || unknown_jump ||
            bounded_callee || self_call || possible_handler;
        use.recheck=input_conflict || stack_argument_address || addressed_slots || stack_overwrite ||
            (pending_vectors&~scalar_vectors) || reused_homes || scratch_homes || require_home;
        use.physical=output_destination();
        use.check_return=!use.physical && !independent_scalar_exit && !literal_exit &&
            (indirect_return_storage || partial_rax_exit || (return_storage && !normal_exit));
        if (padded_fallthrough) {
            // An unclosed continuation can still have an ordinary
            // returning arm. Its positive inputs need a separate check.
            use.recheck=true;
            use.open=true;
        }
        for (unsigned i=0;i<use.count;++i) {
            const auto width=stack_bytes.width(i);
            // A read of a high field alone does not prove the lower
            // bytes of an integer. Keep such a slot out of this pass.
            if (width && (StackMask::bytes(8*i,width/8)&~stack_bytes)) return {};
            use.stack[i]=width;
        }
        // An incomplete table replay can corroborate a stack bank
        // read before dispatch. It cannot add an arm-only position
        // or change the extent after a bad stack join.
        if (!dispatches.empty() && !physical_ready) {
            if (!before.count || before.stack!=use.stack || !closed_dispatches()) return {};
            use.open=true;
        }
        use.floating=static_cast<std::uint16_t>(stack_scalars.mask(use.stack));
        for (unsigned i=0;i<4;++i) {
            const auto reg=win[i];
            auto bits=reads[reg];
            if (scalar_vectors&(1u<<i)) {
                if (bits) return {};
                if (!scalar_reads[i] && extended && (pending_vectors&(1u<<i))) {
                    // A full-register transport may have no typed
                    // consumer inside the body. The declaration and
                    // a real producer must still agree on this bank.
                    use.recheck=true;
                } else if (scalar_reads[i]!=32 && scalar_reads[i]!=64) return {};
                bits=scalar_reads[i];
            } else if (!bits && !(conditional_inputs&(1u<<reg))) {
                if ((forwarded64|restored_wide)&(1u<<reg)) bits=64;
                else if ((forwarded32|restored_inputs)&(1u<<reg)) bits=32;
                bits=std::max(bits,unsigned(passed_homes[i]));
                if (bits) use.relayed|=1u<<i;
            }
            use.bits[i]=static_cast<std::uint8_t>(bits);
        }
        // The first operation can materialize the address of an
        // incoming slot. That can stop the general walk before any
        // argument register is read. Let the byte audit start at entry
        // only if this caller actually prepared a stack argument.
        if (use.discover && std::ranges::count(use.bits,0)>2 &&
            !(input_conflict && rejected_flow && extent<=8192)) return {};
        if (extended && !match_declaration(use)) return {};
        return use;
    }

    void revise_context(Budget &work,bool independent=true) {
        work.refine_stack(stack_use(work.stack_use),independent);
        const auto trial=physical_candidate();
        if (trial) {
            const auto floating=trial.stack[0] ? static_cast<std::uint16_t>(stack_scalars.mask(trial.stack)) : 0;
            work.include(trial,floating,independent);
        } else if (work.context) {
            // Even an incomplete replay can contradict the prior bank.
            auto &prior=work.context;
            if (inconsistent_decode || stack_argument_address || (prior.stack[0] && output_destination()) ||
                (scalar_vectors&~prior.vectors) ||
                std::max(stack_bytes.slots(),unsigned(std::bit_width(written_slots)))>
                    std::ranges::count_if(prior.stack,[](auto bits){return bits!=0;})) prior={};
            for (unsigned i=0;prior && i<4;++i) {
                const auto id=win[i];
                const auto used=reads[id] || ((forwarded32|forwarded64)&(1u<<id)) || (require_home&(1u<<i));
                if ((used && (!prior.bits[i] || (prior.vectors&(1u<<i)))) ||
                    reads[id]>prior.bits[i] || scalar_reads[i]>prior.bits[i]) prior={};
            }
        }
    }

    void record_transfer(unsigned source,bool restored,unsigned bytes) {
        const auto bit=1u<<source;
        if (restored) {
            restored_inputs|=bit;
            if (bytes==255) restored_wide|=bit;
        } else {
            if (bytes==255) forwarded64|=bit;
            if (bytes==15) forwarded32|=bit;
        }
    }

    // A root that ran out of child credit can only use a preserved
    // source after the entry audit has followed it to a real operand.
    // Group by destination so repeated calls share the same paid walk.
    void finish_transfers() {
        if (deferred_inputs.empty() || inconsistent_decode || input_conflict) return;
        std::ranges::sort(deferred_inputs,{},&DeferredInput::target);
        // Distinct destinations share a bounded review pool. A
        // broad relay must not exhaust a later direct group's walk.
        constexpr auto allowance=(1+Budget::target_limit)*win64_read_limit;
        auto work=allowance;
        auto rows=std::span(deferred_inputs);
        while (!rows.empty() && work) {
            const auto target=rows[0].target;
            unsigned count=0,wanted=0;
            do {
                const auto &item=rows[count++];
                if (!reads[item.source]) wanted|=1u<<item.slot;
            } while (count<rows.size() && rows[count].target==target);
            const auto group=rows.first(count);
            rows=rows.subspan(count);
            if (!wanted || abi_at(image,target).id!=AbiId::Win64) continue;
            --work;
            auto proof=cached_stack_reads(image,target,work);
            if (proof.conflict || proof.returned_storage) continue;
            win64_integer_consumers(image,proof,wanted,work,WinConsumer::Observed);
            for (const auto &item:group) {
                if (reads[item.source] || proof.xmm[item.slot] || proof.consumed[item.slot]) continue;
                unsigned used=proof.demanded[item.slot]&item.bytes;
                if (!used && graph && proof.complete && proof.normal && proof.escaped &&
                    !proof.nonhome_escape && (proof.saved_home&(1u<<item.slot))) {
                    const auto mask=win64_format_read(image,target,item.slot,*graph,base,item.site,work);
                    if (!(mask&~item.bytes)) used=mask;
                }
                if (used==255) observed_moves|=1u<<item.source;
                // A narrow comparison is a genuine consumer of an
                // explicitly transported low dword. Neither a high lane
                // alone nor a register copy alone can qualify it.
                if ((used==1 || used==3) && item.bytes==15 && proof.gpr[item.slot]==15)
                    record_transfer(item.source,item.source==win[item.slot],15);
                else if (used==15 || used==255)
                    record_transfer(item.source,item.source==win[item.slot],used);
            }
        }
        budget.reviews+=allowance-work;
    }

    InputProbe run() {
        if (project()) {
            finish_transfers();
            auto result=conclude();
            if (depth && !unix_abi) {
                result.writes=writes;
                result.first_load=first_load;
            }
            if (!depth && (touched&~stack_bytes)) return {CallInputs{.stack_conflict=true}};
            return result;
        }
        if (!depth && budget.guarded) budget.guarded->reset();
        inconsistent_decode=true;
        return {};
    }
    auto resume() -> decltype(&delayed) {
        if (delayed.empty()) return nullptr;
        guarding=false;
        if (!budget.cycles && !exhausted && !inconsistent_decode && !input_conflict && !uncertain_flow) {
            auto &current=static_cast<InputConclusion &>(*this);
            auto saved=current;
            *budget.guarded=conclude();
            current=std::move(saved);
        }
        return &delayed;
    }
    InputProbe conclude() {
        const auto summary=[&](CallInputs inputs={}) {
            // Opaque callees make the input frontier incomplete, but a
            // later overwrite can still exclude their result on every
            // return. Unknown control flow cannot establish that fact.
            const bool complete=!uncertain_flow && !input_conflict && exit_seen;
            // An ordinary nested call in a private frame can leave a
            // register suffix open without sharing our incoming slots.
            // Never use that distinction across an escaped frame or tail.
            const bool private_frame=inputs.caller_trial && !shared_stack && !shared_lifetime &&
                                     !self_call && !padded_fallthrough;
            inputs.closed_stack=!depth && !unix_abi && ((inputs.resolved && !incomplete) || private_frame) &&
                complete && normal_exit && !direct_tail && !open_tail && !unknown_jump && !bounded_callee &&
                !stack_argument_address && !stack_bytes;
            // On a bounded path, retain every directly observed store.
            // Two nested summaries alone do not establish that a write
            // and a return actually occurred together.
            const auto separate=!unix_abi && !return_storage && !rejected_flow && !input_conflict && normal_exit ?
                stored_inputs&returned_inputs&~(complete ? 0u : direct_stores) : 0u;
            const bool local=(untouched || untouched_xmm) && !incomplete && normal_exit && !input_conflict &&
                image.readonly_section(base,bytes.size(),true);
            const auto kept=local ? untouched : 0u;
            const auto vectors=local && complete && !layout && !unknown_jump && !open_tail && !direct_tail &&
                !possible_handler && !shared_lifetime && inputs.resolved && !inputs.unresolved &&
                !inputs.bounded_body && !inputs.encoded ? untouched_xmm : 0u;
            unsigned unused=0,overwritten=0;
            if (depth && !unix_abi && !layout && !inputs.resolved) {
                if (complete && normal_exit && !unknown_jump && !return_storage &&
                    !indirect_return_storage && !high_reads)
                    unused=initial_args&~(frontier|stored_inputs|returned_inputs|possible_returns);
                // An open child can still kill a register on every path
                // before the first read. Later opaque transfers cannot
                // recover its old value. Reuse the bounded join proof,
                // without closing the child's layout or its stack.
                else if (!leaf_only && !possible_handler && !inconsistent_decode &&
                         image.readonly_section(base,bytes.size(),true))
                    overwritten=initial_args&killed_before_read(0)&~(stored_inputs|returned_inputs);
                for (auto reg:slots) if (reads[reg]) {
                    unused&=~(1u<<reg);
                    overwritten&=~(1u<<reg);
                }
            }
            const auto &widths=inputs.trial.stack[0] ? inputs.trial.stack : inputs.stack;
            if (!depth && widths[0] && !input_conflict) {
                if (extended) {
                    const auto total=4+stack_bytes.slots();
                    const bool object=extended->optional_object && total==extended->count+1;
                    if (total==extended->count+unsigned(object))
                        inputs.stack_floating=static_cast<std::uint16_t>((extended->floating<<unsigned(object))>>4);
                } else if (!layout)
                    inputs.stack_floating=static_cast<std::uint16_t>(stack_scalars.mask(widths));
            }
            const bool returning=depth && !unix_abi && complete && !unknown_jump && !open_tail &&
                (normal_exit || direct_tail) && !return_storage && !indirect_return_storage &&
                !high_reads && inputs.count && !inputs.bounded_body;
            InputProbe result{inputs,stored_inputs,returned_inputs,CallEnd::Returns,
                frame_only && !incomplete && exit_seen,complete ? possible_returns : ~0u,separate,kept,unused,returning,
                depth==1 && !unix_abi && exhausted && !rejected_flow && !input_conflict &&
                    !unknown_jump && !tail_transfer && !possible_handler && !return_storage &&
                    !indirect_return_storage && !stack_bytes && !stack_argument_address &&
                    !layout && !extended && inputs.count && !inputs.vectors,normal_exit,
                stack_bytes,false,false,overwritten,
                returning && !incomplete && !layout && stack_bytes && !stack_overwrite &&
                    !unverified_tail && !stack_argument_address && !shared_lifetime &&
                    !inputs.encoded && !inputs.bounded_body && !inputs.required && !inputs.unresolved,
                returning && normal_exit && !tail_transfer && !layout && !extended && stack_bytes &&
                    !stack_overwrite && !stack_argument_address && !shared_stack && !shared_lifetime &&
                    !inputs.encoded && !inputs.required && !possible_handler && !self_call &&
                    !pending_vectors && !typed_vectors && !scalar_vectors,
                first_cell_only && !frame_only && (kept&(1u<<win[0])) && returning &&
                    inputs.resolved && inputs.count==1 && !inputs.vectors && !stack_bytes &&
                    !inputs.required && !inputs.unresolved && !inputs.encoded,
                vectors,complete ? helper_rax() : HelperRax::Unknown};
            result.closed_return=!unix_abi && complete && !incomplete && !unknown_jump && !open_tail &&
                (normal_exit || verified_tail) && all_tails_closed && !possible_handler && !shared_lifetime &&
                !stack_argument_address && !stack_bytes && !written_slots && !require_home && !scratch_homes &&
                !return_storage && !indirect_return_storage && !padded_fallthrough && !self_call &&
                inputs.resolved && !inputs.bounded_body && !inputs.unresolved && !inputs.required &&
                !inputs.stack[0] && !inputs.alternatives && !inputs.trial;
            result.supplies_rax=result.closed_return && all_tails_fresh && !inherited_result &&
                !partial_rax_exit && !returned_inputs && !uncertain_flow &&
                !(unknown_result_call && (depth || returns_call_result));
            return result;
        };
        // A write alone cannot establish an incoming parameter.
        // Do not infer a shorter signature by ignoring a final spill.
        if (written_slots && std::bit_width(written_slots)>stack_bytes.slots())
            input_conflict=incomplete=true;
        // A single addressed slot can be used for scalar scratch only
        // if independently read and written. A byte write to part of a
        // slot cannot corroborate this use. Never combine two cutoffs.
        if (addressed_slots && (partial_rax_exit || !std::has_single_bit(addressed_slots) ||
            !scalar_slot_writes)) input_conflict=true;
        // Require a separate narrow result and no return aliases before
        // testing the observed inputs against independent callers.
        if ((partial_rax_exit || addressed_slots) && (!narrow_exit || returned_inputs || return_entry_pointer ||
            return_storage || indirect_return_storage || uncertain_return ||
            self_call || direct_tail || open_tail || unknown_jump || possible_handler ||
            stack_argument_address || written_slots!=addressed_slots ||
            stack_overwrite || require_home || scratch_homes || (scalar_vectors&~typed_vectors)))
            input_conflict=true;
        // Preserve only the locally observed inputs. Padding supplies
        // neither a return nor a no-return contract. Require a real RET
        // on another path and a separate, verified next runtime entry.
        if (padded_fallthrough && ((!normal_exit && !exhausted) || input_conflict ||
            indirect_return_storage || unknown_jump || open_tail || self_call ||
            !padded_runtime_exit(image,base,base+extent))) {
            incomplete=uncertain_flow=rejected_flow=true;
            frontier|=initial_args;
        }
        if (merged_outgoing&consumed_outgoing) {
            incomplete=uncertain_flow=rejected_flow=true;
            return summary();
        }
        if (!dispatches.empty()) {
            // A later branch can bypass a table guard. Do not certify
            // inputs until the entire graph has been visited and checked.
            // A nested call with an unknown prototype can leave argument
            // slots open without introducing a new edge into this switch.
            // Unknown jumps or incomplete discovery still invalidate it.
            if (uncertain_flow || input_conflict || unknown_jump || inconsistent_decode || !normal_exit) return {};
            if (!closed_dispatches()) return {};
        }
        // Only use independently decoded reads. An inconsistent path,
        // an unverified dispatch or a conflict while decoding must
        // invalidate even the caller-only interpretation.
        physical_ready=!input_conflict && !inconsistent_decode;
        CallInputs result;
        unsigned observed=0;
        for (unsigned i=0;i<slots.size();++i) {
            const auto reg=slots[i];
            if (reads[reg]) {
                result.bits[i]=reads[reg];
                result.count=i+1;
                observed|=1u<<i;
            } else if (frontier&(1u<<reg)) result.unresolved|=1u<<i;
        }
        // A budget cutoff may still be retried. Never use the bounded
        // prefix alone to justify two different incomplete regions.
        if (padded_fallthrough && (uncertain_flow || !normal_exit)) return summary(result);
        // An interrupted proof may use the ordinary bounded retry. Do
        // not certify even a prefix from an unverified home reload.
        for (unsigned i=0;i<exposed_reads.size();++i) {
            if (!exposed_reads[i]) continue;
            if (exhausted && uncertain_flow && !rejected_flow && !unknown_jump) {
                // Let a complete retry see later home accesses first.
                // Beyond its window only a separate, full-width read
                // can back a stack trial, still subject to caller checks.
                if (extent<=retry_limit || !local_cutoff || !stack_bytes || depth || layout || extended ||
                    unix_abi || scratch_homes || reads[win[i]]<exposed_reads[i]) return summary(result);
                continue;
            }
            const bool partial=(uncertain_flow || unknown_jump);
            // On an open path keep only a tentative, fully observed bank.
            // Neither a homed register nor another caller can supply a
            // missing read here. scalar_trial still requires peers.
            const bool tentative=partial && !layout && !extended && !depth && !unix_abi &&
                stack_bytes && observed==15 && !scalar_vectors && !pending_vectors;
            if ((partial && !tentative) || reads[win[i]]<exposed_reads[i]) require_home|=1u<<i;
        }
        // Passing a home address is never itself evidence of an
        // argument. Require a separate observed use at that ordinal,
        // before consulting callers for any missing definitions.
        if (scratch_homes) {
            if ((!scalar_vectors && !stack_bytes) || (scratch_homes&~(observed|typed_vectors)) ||
                require_home || !normal_exit) input_conflict=true;
            for (unsigned i=0;i<4;++i)
                if ((scratch_homes&(1u<<i)) && (non_scratch_writes&(255u<<(8*i)))) input_conflict=true;
        }
        // A fixed import before alignment leaves the continuation open.
        // A separate narrow return and the complete set of observed
        // positions can support a trial, never a closed signature.
        const bool require_trial=reused_homes ||
            (padded_fallthrough && (stack_bytes || scalar_vectors || pending_vectors));
        // Alignment after an import does not prove a scalar return. A
        // complete bank already read before the alignment can still
        // corroborate an earlier, independently supported caller trial.
        observed_before_padding=padded_fallthrough && !input_conflict && observed==15 && stack_bytes &&
            !reused_homes && !require_home && !scratch_homes && normal_exit && !uncertain_flow &&
            !self_call && !direct_tail && !open_tail && !unknown_jump && !written_slots &&
            !scalar_vectors && !pending_vectors && !high_reads && !stored_inputs;
        // Writing a pointee such as an ordinary out parameter does
        // not rule out a scalar status. Every actual RET must define
        // a narrow RAX, with no pointer echo, and every position must
        // have a direct consumer. The aligned import remains an open
        // exit. Demand independent definitions in this very caller.
        const bool padded_scalar=padded_fallthrough && !independent_scalar_exit && narrow_exit &&
            !wide_exit && !unchanged_rax_exit && !partial_rax_exit && !uncertain_return &&
            !return_entry_pointer && !stack_bytes && !stack_overwrite && !addressed_slots &&
            scalar_vectors && !layout && !extended && !shared_lifetime && !bounded_callee &&
            !unsupported_vectors && !exhausted && !rejected_flow;
        if (require_trial && ((observed|typed_vectors)!=15 || (!stack_bytes && !scalar_vectors) ||
            (reused_homes && padded_fallthrough) ||
            (reused_homes&~observed) || returned_inputs || (uncertain_return && (stored_inputs || reused_homes)) ||
            require_home || scratch_homes || !normal_exit || (!independent_scalar_exit && !padded_scalar) || uncertain_flow ||
            return_storage || indirect_return_storage || self_call || direct_tail || open_tail || unknown_jump ||
            possible_handler || written_slots || (scalar_vectors&~typed_vectors))) input_conflict=true;
        if (require_home) {
            if (!stack_bytes) {
                result.trial=home_trial(result,observed);
                if (result.trial) return summary(result);
            }
            // An escaped home can be overwritten by the helper. Its
            // reload cannot create a callee read. A separate stack
            // argument establishes the ordinal, while the caller and
            // matching peers have to prove each missing GPR setter.
            if (!stack_bytes || depth || unix_abi || layout || extended || !normal_exit ||
                (scalar_vectors&require_home) || (pending_vectors&require_home) ||
                self_call || unknown_jump || return_storage || indirect_return_storage ||
                stack_argument_address || leaf_only || shared_lifetime) input_conflict=true;
            else if (!input_conflict) {
                auto trial=scalar_trial(result,observed);
                if (trial) {
                    trial.peers=true;
                    trial.required|=static_cast<std::uint8_t>(require_home);
                }
                // Keep the independent read positions if the callers
                // cannot corroborate the exposed register at this site.
                auto physical=scalar_vectors ? CallInputs{} : scalar_layout(result,observed);
                physical.resolved=false;
                physical.trial=trial;
                return summary(physical);
            }
        }
        if (depth && !unix_abi && (scalar_vectors || pending_vectors)) {
            // Nested transfers have no caller-site fallback. Never
            // publish an open bank or use its XMM slots as GPR inputs.
            if (incomplete || !normal_exit || direct_tail || layout || extended || shared_lifetime ||
                input_conflict || inconsistent_decode || uncertain_flow || stack_bytes || written_slots)
                return summary();
            auto scalar=scalar_layout(result,observed);
            if (!scalar.resolved || !scalar.vectors || scalar.required || scalar.unresolved) return summary();
            return summary(scalar);
        }
        if (!depth && !unix_abi && (stack_bytes || extended || scalar_vectors || pending_vectors)) {
            auto scalar=require_trial ? CallInputs{} : scalar_layout(result,observed);
            if (!scalar.resolved && !scalar.stack[0] && !scalar.vectors)
                scalar.trial=scalar_trial(result,observed);
            if (scalar.trial && padded_scalar) scalar.trial.site_only=true;
            return summary(scalar);
        }
        // Keep these reads for the current call's physical display.
        // Recursive transfers also preserve storage and return aliases.
        if (self_call && (!independent_return || uncertain_flow || input_conflict || unknown_jump ||
            open_tail || return_storage || indirect_return_storage || return_entry_pointer ||
            (uncertain_return && !narrow_exit))) return summary(result);
        if (return_storage && (!layout || layout->unknown_return)) {
            // An echoed destination prevents an ordered call. It does
            // not undo actual register reads. Keep only 64-bit reads
            // from an unbroken bank, for physical display at a caller
            // that can prove these registers still hold entry values.
            if (!depth && !unix_abi && !layout && !extended && !shared_lifetime &&
                !leaf_only && !self_call && normal_exit && !input_conflict && !uncertain_flow &&
                !inconsistent_decode && !unknown_jump && !open_tail && !direct_tail &&
                !stack_argument_address && !high_reads && !result.unresolved &&
                observed==(1u<<result.count)-1)
                for (unsigned i=0;i<result.count;++i)
                    if (result.bits[i]==64) result.entry_reads|=1u<<i;
            // A helper can return the pointer it updated. Its positive
            // reads still belong to the parent's transfer, including a
            // sparse bank. Close only a complete ordinary register bank.
            if (depth && !unix_abi && !layout && !extended && !shared_lifetime &&
                !leaf_only && !self_call && (normal_exit || direct_tail || open_tail) &&
                !input_conflict && !uncertain_flow &&
                !inconsistent_decode && (!unknown_jump || (normal_exit && open_tail)) &&
                !stack_argument_address && !(high_reads&~low_reads) && !require_home &&
                !typed_vectors && !pending_vectors && !scalar_vectors && !written_slots &&
                observed) {
                result.resolved=observed==(1u<<result.count)-1 && !incomplete && !open_tail && !direct_tail &&
                    !frontier && !result.unresolved && !stack_bytes && !possible_handler;
                return summary(result);
            }
            return depth ? summary() : summary(result);
        }
        const bool high_only=(high_reads&~low_reads)!=0;
        const bool contiguous=observed==(1u<<result.count)-1;
        const bool closed_body=!incomplete && exit_seen && contiguous && (!high_only || layout);
        result.resolved=closed_body;
        if (shared_lifetime) {
            // A base variant can receive a VTT argument. The complete
            // variant is a check on observed positions, not a prototype
            // that can manufacture an unread slot for this shared entry.
            if (result.bits[0] && result.bits[0]!=64) return summary();
            auto compatible=result;
            result.resolved=closed_body && !high_only && result.bits[0]==64 &&
                result.count==layout->count && reconcile(compatible);
            if (result.resolved) {
                result.bits=compatible.bits;
                result.required=compatible.required;
                result.corroborate=true;
            }
            // A VTT would shift the last argument one position to the
            // right. Require that extra input to be dead at every opaque
            // transfer. A nested base call can pass this evidence up only
            // if no width needs verification at its caller. A constructor
            // or destructor has no hidden aggregate result to return.
            if (!result.resolved && !unix_abi && !uncertain_flow && !input_conflict &&
                normal_exit && !high_only && result.bits[0]==64 && contiguous &&
                result.count==layout->count && result.count<slots.size() &&
                !(frontier&(1u<<slots[result.count])) && !return_storage &&
                reconcile(compatible) && (!depth || !compatible.required)) {
                result.unresolved=0;
                result.required=compatible.required;
                result.resolved=result.corroborate=true;
            }
            return summary(result);
        }
        // Check a forwarded slot against the encoded width and require
        // independent preparation by the original caller. Do not let the
        // trial fill gaps in anonymous bodies or create a stack argument.
        if (layout && !depth && !unix_abi && !input_conflict && !indirect_return_storage &&
            (forwarded32 || forwarded64) && result.count<=layout->count && layout->count<=slots.size()) {
            auto trial=result;
            auto supplied=observed;
            for (unsigned i=0;i<layout->count;++i) {
                if (result.bits[i]) continue;
                const auto width=layout->bits[i];
                const auto mask=1u<<slots[i];
                if (!(width==32 && (forwarded32&mask)) && !(width==64 && (forwarded64&mask))) continue;
                trial.bits[i]=width;
                trial.count=std::max(trial.count,i+1);
                trial.required|=1u<<i;
                supplied|=1u<<i;
            }
            if (supplied!=observed && supplied==(1u<<layout->count)-1 &&
                reconcile(trial) && trial.encoded && trial.count==layout->count) {
                trial.corroborate=trial.resolved=true;
                return summary(trial);
            }
        }
        if (!reconcile(result)) return summary();
        // A Win64 hidden destination has to be returned on every
        // ordinary exit. An opaque call on one path is only a possible
        // echo. A zero-extended exit, literal, or retained input field
        // from before the first store gives independent counterevidence.
        // A normal untouched RAX is also independent of the argument
        // registers. Never overrule an explicit alias or open branch.
        const bool independent_exit=!depth && !unix_abi && !return_storage &&
            !uncertain_flow && !input_conflict && !unknown_jump && !open_tail && normal_exit &&
            ((unchanged_rax_exit && !direct_tail) || (!layout &&
             (independent_scalar_exit || (!returned_inputs && !return_entry_pointer)) &&
             (narrow_exit || literal_exit || !(indirect_return_storage&~field_exits))));
        const bool storage_risk=indirect_return_storage && !independent_exit && (!layout || layout->unknown_return);
        if (storage_risk) result.resolved=false;
        if (result.encoded && !storage_risk && !input_conflict) {
            // Report a contiguous, observed physical layout compatible with
            // the encoding even if the body later transfers to opaque code.
            const bool observed_prefix=result.count && observed==(1u<<result.count)-1;
            // A normal exit with zero-extended EAX rules out echoing an
            // arbitrary return-storage pointer omitted by an Itanium name.
            // A qualified member can leave this unused and forward its
            // result from a verified, scalar-only import. The import has
            // no address input, so it cannot fill a hidden destination.
            // This supplies neither an RAX width nor an implicit setter.
            const bool member_transfer=layout->qualified_member && !depth && !unix_abi &&
                result.count>=2 && result.required==1 && observed==(1u<<result.count)-2u &&
                uncertain_return && only_scalar_imports && normal_exit && !tail_transfer &&
                !possible_handler && !incomplete && !uncertain_flow && !self_call && !high_only &&
                !stored_inputs && !returned_inputs && !possible_returns && !return_entry_pointer &&
                !return_storage && !indirect_return_storage;
            const bool return_corroborated=!layout->unknown_return || narrow_exit ||
                member_transfer ||
                (exit_seen && !uncertain_flow && !uncertain_return && !return_entry_pointer);
            const bool declared_trial=!depth && !unix_abi && observed && result.required &&
                result.corroborate && layout->optional_object && result.count==layout->count &&
                result.count<slots.size() && !high_reads && !leaf_only;
            result.resolved=closed_body || observed_prefix || declared_trial ||
                ((observed || exit_seen) && return_corroborated);
            if (result.resolved && !closed_body) result.corroborate=true;
        }
        const bool bounded_prefix=!unix_abi && uncertain_flow && !rejected_flow && normal_exit && narrow_exit &&
            !deferred_vectors;
        if (!layout && !result.resolved && !storage_risk && !input_conflict && !high_only &&
            (!uncertain_flow || bounded_prefix) && exit_seen &&
            result.count && observed==(1u<<result.count)-1 && !result.unresolved &&
            (!unix_abi || !deferred_vectors)) {
            // A known transfer boundary can leave the already consumed
            // integer prefix intact. Other Win64 argument classes share
            // those ordinal slots and still need a call-site check.
            result.resolved=result.corroborate=true;
            result.bounded_body=bounded_prefix || bounded_callee;
        }
        if (leaf_only && !closed_body) return {};
        // Only the outermost call site can test the remaining positions.
        // A branch cutoff, a moved value or a home-area reload is not an
        // unchanged register merely surviving into an opaque subcall.
        if (!depth && !unix_abi && !layout && !result.resolved && !uncertain_flow &&
            !input_conflict && !storage_risk && !high_only && contiguous && !(unknown_jump && computed_exit) &&
            (normal_exit || (direct_tail && !open_tail && !unknown_jump)) &&
            result.count && result.unresolved && !leaf_only) {
            unsigned suffix=0;
            for (unsigned i=result.count;i<slots.size();++i) suffix|=1u<<slots[i];
            result.caller_trial=!((displaced|restored_inputs)&suffix);
        }
        if (!depth && unix_abi && !layout && !shared_lifetime && !result.resolved &&
            !result.required && normal_exit && !storage_risk && !input_conflict)
            for (unsigned i=0;i<result.count;++i)
                if (result.bits[i]==32 && ((entry_read32|(local_cutoff ? cutoff_read32 : 0))&(1u<<slots[i])))
                    result.entry_reads|=1u<<i;
        // A complete observed register bank can survive an unfinished
        // control-flow walk. Keep it conditional on a complete local
        // assignment group and the same shape at independent callers.
        // This is never an interprocedural or hidden-result contract.
        // A verified prefix can still fail the isolated-caller check.
        // Keep the independent peer proof available after the final
        // replay. It still requires every local setter, an agreeing
        // bank at another call and no competing preparation.
        const bool corroborate_prefix=result.bounded_body && bounded_prefix && refine &&
            exhausted && !possible_handler && !unknown_jump && !open_tail && !indirect_return_storage;
        if (!depth && !unix_abi && !layout && !leaf_only && (!result.resolved || corroborate_prefix) &&
            !result.encoded && !result.required && !input_conflict && !high_only && contiguous &&
            !return_storage && (!storage_risk || partial_result_trial()) && !self_call && !inconsistent_decode &&
            !stack_argument_address && !written_slots && !padded_fallthrough &&
            result.count>=2 && (normal_exit || direct_tail || exhausted)) {
            for (unsigned i=0;i<result.count;++i)
                result.trial.bits[i]=static_cast<std::uint8_t>(result.bits[i]);
            result.trial.peers=true;
            if (!covered_dispatch(result.trial)) result.trial={};
        }
        return summary(result);
    }
};

bool leaf_entry(const Image &image,U32 target,const PeSection &section,unsigned *work=nullptr) {
    if (target==section.rva) return true;
    if (!(target%8) && target-section.rva>=3 && image.contiguous_code(target-3,4)) {
        const auto preceding=image.at(target-3,true);
        if (preceding.size()>=3 && std::all_of(preceding.begin(),preceding.begin()+3,[](auto b){return b==0xcc;}))
            return true;
    }
    const auto earlier=image.preceding_runtime_end(target);
    if (earlier && *earlier==target) return true;
    // Several adjacent leaves can share the gap between unwind rows.
    // Decode forward from an independent boundary. A RET byte inside
    // another instruction, or a branch into the candidate, is insufficient.
    constexpr unsigned limit=512;
    const U32 start=std::max(section.rva,earlier.value_or(section.rva));
    if (target%4 || start>=target || target-start>limit ||
        !image.contiguous_code(start,target-start+1)) return false;
    auto bytes=image.at(start,true);
    if (bytes.size()<target-start) return false;
    bytes=bytes.first(target-start);
    std::bitset<limit> starts,branches;
    bool closed=true;
    while (!bytes.empty()) {
        if (work) {
            if (!*work) return false;
            --*work;
        }
        const auto pc=target-static_cast<U32>(bytes.size());
        if (closed && bytes.front()==0xcc) {
            bytes=bytes.subspan(1);
            continue;
        }
        Ins ins;
        Operand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data_selected(bytes,ins,ops)) return false;
        starts.set(pc-start);
        bytes=bytes.subspan(ins.length);
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (ins.meta.category==ZYDIS_CATEGORY_RET) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_count_visible) return false;
            closed=true;
            continue;
        }
        const auto category=ins.meta.category;
        if (category==ZYDIS_CATEGORY_CALL || category==ZYDIS_CATEGORY_INTERRUPT ||
            category==ZYDIS_CATEGORY_SYSRET || category==ZYDIS_CATEGORY_SYSCALL ||
            category==ZYDIS_CATEGORY_SYSTEM || terminal_instruction(ins,image.pe.subsystem)) return false;
        closed=category==ZYDIS_CATEGORY_UNCOND_BR;
        if (closed || category==ZYDIS_CATEGORY_COND_BR) {
            if (ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !ops[0].imm.is_relative) return false;
            const auto dest=std::int64_t(pc)+ins.length+ops[0].imm.value.s;
            if (dest>=start && dest<target) branches.set(static_cast<unsigned>(dest-start));
            else {
                if (dest<=0 || dest>=UINT32_MAX || dest==target) return false;
                const auto address=static_cast<U32>(dest);
                const auto piece=image.runtime_piece(address);
                // A preceding leaf may branch to an ordinary import
                // thunk and return on its fallthrough arm. Keep the
                // latter open until its own terminator is decoded.
                if (!(closed && piece && piece->entry==dest && piece->begin==dest) &&
                    !import_probe(image,address).inputs.resolved) return false;
            }
        }
        for (unsigned i=0;i<ins.operand_count;++i)
            if (ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && gpr_number(ops[i].reg.value)==4) return false;
    }
    return closed && (branches&~starts).none();
}

unsigned leaf_window(const Image &image,U32 target,std::size_t limit,bool inferred,unsigned *work=nullptr) {
    auto window=image.inferred_length(target,limit);
    if (image.coff) if (auto next=image.coff->load(image).next_named_address(target))
        window=std::min(window,std::size_t(*next-target));
    const auto *section=image.readonly_section(target,window,true);
    if (!section || (inferred && !leaf_entry(image,target,*section,work))) return 0;
    return static_cast<unsigned>(window);
}

// Validate the entire conditional leaf, including the null-result
// exit. Every guard must inspect an unchanged integer position of
// the independently authenticated provider. A local symbol naming
// additional inputs, an unproved jump or an interior entry stops us.
InputProbe guarded_transfer(const Image &image,U32 target,WinImportResult *kind) {
    if (!image.import_directory.present || image.symbols) return {};
    const auto original=image.at(target,true);
    auto bytes=original;
    if (bytes.size()<7) return {};
    if (bytes.front()==0xf3 && !std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4))
        bytes=bytes.subspan(4);
    const unsigned prefix=bytes.front()>=0x40 && bytes.front()<=0x4f;
    if (bytes[prefix]!=0x85 && bytes[prefix]!=0x83) return {};
    if ((image.has_entry() && target==image.pe.entry_rva) || image.runtime_piece(target) ||
        image.go_code(target) || image.vectorcall_entry(target)) return {};
    const auto label=linkage_name(image,target);
    if (!label || !label->primary.empty()) return {};
    std::array<unsigned,4> guards{};
    U32 failed=0;
    InputProbe child;
    WinImportResult result{};
    for (unsigned i=0;i<4;++i) {
        Ins ins;
        Operand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(bytes,ins,ops) || ins.operand_count_visible!=2 ||
            ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (ops[0].size!=32 && ops[0].size!=64))
            return {};
        const auto reg=ops[0].reg.value;
        const bool test=ins.mnemonic==ZYDIS_MNEMONIC_TEST &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].reg.value==reg;
        const bool cmp=ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
            ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !ops[1].imm.value.u;
        if (!test && !cmp) return {};
        const auto id=gpr_number(reg);
        const auto slot=id==1 ? 0 : id==2 ? 1 : id==8 ? 2 : id==9 ? 3 : -1;
        if (slot<0 || guards[slot]) return {};
        guards[slot]=ops[0].size;
        bytes=bytes.subspan(ins.length);
        if (!intel_decoder().read(bytes,ins,ops) || ins.operand_count_visible!=1 ||
            ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !ops[0].imm.is_relative) return {};
        bytes=bytes.subspan(ins.length);
        const auto dest=std::int64_t(target)+static_cast<std::int64_t>(original.size()-bytes.size())+
                        ops[0].imm.value.s;
        if (dest<=0 || dest>UINT32_MAX) return {};
        const auto addr=static_cast<U32>(dest);
        if (ins.mnemonic==ZYDIS_MNEMONIC_JZ) {
            if (failed && addr!=failed) return {};
            failed=addr;
            continue;
        }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_JNZ || bytes.size()<3 ||
            (bytes[0]!=0x31 && bytes[0]!=0x33) || bytes[1]!=0xc0 || bytes[2]!=0xc3) return {};
        const auto used=static_cast<unsigned>(original.size()-bytes.size()+3);
        if (used>UINT32_MAX-target || (failed && failed!=target+used-3) ||
            (addr>=target && addr<target+used) || (image.has_entry() && addr==image.pe.entry_rva) ||
            image.go_code(addr) || image.runtime_piece(addr)) return {};
        child=runtime_probe(ordinary_import_thunk_name(image,addr),&result);
        const auto &in=child.inputs;
        if (!child.closed_return || !child.supplies_rax || !in.count || in.count>guards.size() ||
            in.vectors || in.unresolved || in.alternatives || in.required) return {};
        for (unsigned n=0;n<guards.size();++n)
            if (guards[n] && (n>=in.count || guards[n]!=in.bits[n])) return {};
        const auto *section=image.readonly_section(target,used,true);
        if (!section || image.inferred_length(target,used)!=used || !image.contiguous_code(target,used) ||
            !image.loader_unchanged(target,used) || !leaf_entry(image,target,*section)) return {};
        if (image.coff) if (const auto next=image.coff->load(image).next_named_address(target))
            if (*next<target+used) return {};
        if (kind) *kind=result;
        return child;
    }
    return {};
}

// A tail transfer with no argument or stack changes can be checked
// against the destination's full input analysis. Nested summaries have
// no way to validate the outer caller's stack stores or scalar setup.
U32 forwarding_entry(U32 target,std::span<const std::uint8_t> code,bool bounded) {
    if (code.empty() || (bounded && code.size()>32)) return 0;
    unsigned off=0;
    if (code.size()>=4 && code[0]==0xf3 && code[1]==0x0f && code[2]==0x1e && code[3]==0xfa) off=4;
    // A frame-pointer-only prologue immediately undone before the jump.
    if (bounded && code.size()>=off+5 && code[off]==0x55 && code[off+1]==0x48 &&
        ((code[off+2]==0x89 && code[off+3]==0xe5) || (code[off+2]==0x8b && code[off+3]==0xec)) &&
        code[off+4]==0x5d) off+=5;
    if (code.size()<off+2 || (code[off]!=0xe9 && code[off]!=0xeb)) return 0;
    Ins ins;
    Operand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(code.subspan(off),ins,ops) || ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
        ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !ops[0].imm.is_relative) return 0;
    off+=ins.length;
    const auto dest=std::int64_t(target)+off+ops[0].imm.value.s;
    if (dest<=0 || dest>=UINT32_MAX || (dest>=target && dest<std::int64_t(target)+off)) return 0;
    if (bounded && !std::ranges::all_of(code.subspan(off),[](auto byte){return byte==0xcc || byte==0x90;}))
        return 0;
    return static_cast<U32>(dest);
}

// A small wrapper can assign a fixed argument and delegate to a
// non-returning helper. Check the helper with only those incoming
// values removed. Never carry an open signature or a no-return fact
// into ordinary interprocedural analysis.
bool empty_terminal_wrapper(const InputTransfer &probe) {
    const auto &image=probe.image;
    const auto target=probe.base;
    const auto code=probe.bytes;
    if (code.size()<10 || code.size()>64 || code.back()!=0xcc) return false;
    const auto end=target+static_cast<U32>(code.size());
    unsigned supplied=0,off=0;
    if (const auto frame=image.fixed_stack_allocation(end-1)) {
        if (frame->begin!=target || frame->end!=end || frame->bytes<32 || frame->probe_call) return false;
        off=frame->body-target;
    } else if (const auto frame=checked_pointer_frame(image,target,end)) {
        if (frame->bytes<32 || frame->probe_call) return false;
        off=frame->body-target;
    } else return false;
    unsigned steps=unsigned(code.size());
    using Route=FunctionCFG::Route;
    return probe.suffix(off,steps,[&](const MicroOp &op,const auto &flow) {
        const auto &ins=*op.ins;
        const auto *ops=op.operands.data();
        off=flow.ip+flow.length-target;
        if (ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
            const auto dest=flow.target;
            if (ins.length!=5 || !ins.raw.imm[0].is_relative || !supplied || !dest ||
                dest>=image.pe.image_size || off==code.size() ||
                !std::ranges::all_of(code.subspan(off),[](auto b){return b==0xcc || b==0x90;}))
                return Route::Reject;
            const auto piece=image.runtime_piece(dest);
            if (!piece || !piece->win64_unwind || piece->entry!=dest || piece->begin!=dest ||
                piece->end!=piece->entry_end || piece->end<=dest || piece->end-dest>256 ||
                (piece->end>target && dest<target+code.size()) ||
                (image.has_entry() && dest==image.pe.entry_rva) || image.go_code(dest) ||
                image.vectorcall_entry(dest)) return Route::Reject;
            const auto bytes=image.at(dest,true);
            const auto n=piece->end-dest;
            if (bytes.size()<n || !image.readonly_section(dest,n,true) ||
                !image.loader_unchanged(dest,n) || !image.contiguous_code(dest,n)) return Route::Reject;
            const auto name=linkage_name(image,dest);
            if (!name || !name->alternate.empty()) return Route::Reject;
            if (!name->primary.empty()) {
                const auto encoded=input_encoding(image,dest,name->primary);
                if (encoded.incompatible || !encoded.layout || encoded.layout->extended_win64()) return Route::Reject;
                for (unsigned i=0;i<encoded.layout->count;++i)
                    if (!(supplied&(1u<<InputTransfer::win[i]))) return Route::Reject;
            }
            ExceptionPaths paths;
            const bool handler=piece->handler_flags || piece->handler || piece->handler_data;
            if (handler) {
                paths=ExceptionRootScan(image).get(*piece,false);
                if (!paths.gnu_roots || !paths.cleanup_only || paths.paths.empty() || paths.paths.size()>8)
                    return Route::Reject;
            }
            Budget work{probe.budget,Budget::instruction_limit};
            work.active[0]=dest;
            auto check=std::make_unique<InputTransfer>(image,bytes.first(n),dest,n,work,0,nullptr,false,false,handler);
            check->remaining=128;
            check->silent_work=check->late_work=0;
            if (handler) check->cleanups=&paths;
            for (auto reg:InputTransfer::win) if (supplied&(1u<<reg)) check->initial.values[reg]={};
            check->run();
            return !work.cycles && check->empty_terminal() ? Route::Done : Route::Reject;
        }
        if (!visible_data(ins) || ins.operand_count_visible!=2 || ins.address_width!=64 ||
            (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            ops[0].size<32) return Route::Reject;
        const auto reg=gpr_number(ops[0].reg.value);
        if (reg<0 || std::ranges::find(InputTransfer::win,reg)==std::end(InputTransfer::win)) return Route::Reject;
        const bool address=ins.mnemonic==ZYDIS_MNEMONIC_LEA && ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            ops[1].mem.base==ZYDIS_REGISTER_RIP && ops[1].mem.index==ZYDIS_REGISTER_NONE;
        if (!address && (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE))
            return Route::Reject;
        supplied|=1u<<reg;
        return Route::Fall;
    });
}

InputProbe inspect(const Image &image,U32 target,Budget &budget,unsigned depth,bool *skipped,U32 *forward) {
    if (depth>=budget.active.size() ||
        std::find(budget.active.begin(),budget.active.begin()+depth,target)!=budget.active.begin()+depth ||
        (image.has_entry() && target==image.pe.entry_rva) || image.go_code(target) ||
        (!image.sysv_abi() && (!image.pe.pe64 || image.pe.machine!=0x8664 ||
                               !windows_user_subsystem(image.pe.subsystem)))) return {};
    for (unsigned i=0;i<budget.count;++i) {
        const auto &prior=budget.closed[i];
        if (prior.parent!=UINT32_MAX && (depth!=2 || prior.parent!=budget.active[1])) continue;
        if (prior.target==target && (prior.level==depth || (i>=budget.inherited && prior.probe.inputs.resolved)))
            return prior.probe;
    }
    if (!budget.targets || !budget.instructions) {
        if (skipped) *skipped=true;
        return {};
    }
    if (depth && budget.nested && !image.sysv_abi()) {
        // An independent child must have finished before its last
        // instruction credit. Reserve that credit on a hit as well.
        // Replay isolated checks separately. They never competed for
        // the parent's ordinary instruction allowance on a cold walk.
        auto available=budget.instructions-1;
        if (const auto cached=budget.nested->find(target,depth,available)) {
            // A failed table replay still required temporary headroom.
            // Availability includes it, only ordinary work stays spent.
            budget.instructions=available+1+cached->reserve;
            --budget.targets;
            budget.reviews+=cached->reviews;
            budget.remember(target,cached->probe,depth);
            return cached->probe;
        }
    }
    if (!depth && !image.sysv_abi()) {
        const auto imported=import_probe(image,target);
        if (imported.inputs.resolved || imported.end!=CallEnd::Returns) return imported;
    }
    const auto raw=linkage_name(image,target);
    if (!raw) return {};
    const auto encoding=input_encoding(image,target,raw->primary);
    if (encoding.incompatible) return {};
    const auto &layout=encoding.layout;
    const bool shared=!raw->alternate.empty();
    if (!image.sysv_abi() && layout && layout->extended_win64() && depth) return {};
    if (shared && !layout) return {};
    if (!depth) budget.optional_void=!shared && layout && layout->optional_object && !layout->count;

    const auto bytes=image.at(target,true);
    auto piece=image.runtime_piece(target);
    unsigned extent=0;
    bool inferred_leaf=false;
    if (piece) {
        if (piece->entry!=target || piece->begin!=target || piece->end<=target) return {};
        extent=piece->end-target;
    } else if (!image.symbols && !shared) {
        // A PE leaf may have a named entry and no unwind row. Bound the
        // search with mapped text and the next known entry. Every path must
        // close before the search boundary; it is not a function extent.
        inferred_leaf=raw->primary.empty();
        // Nested calls share the caller's path and instruction allowance.
        // Keep the short anonymous window there. A root request can use
        // its own budget to prove a longer leaf.
        const auto limit=inferred_leaf ? (depth ? std::size_t{96} : std::size_t{512}) : std::size_t(InputTransfer::limit);
        extent=leaf_window(image,target,std::min(bytes.size(),limit),inferred_leaf);
    }
    const auto n=std::min(extent,InputTransfer::limit);
    if (!n || bytes.size()<n || !image.contiguous_code(target,n)) return {};
    if (forward && !depth && !image.sysv_abi() && raw->primary.empty() && !shared && !layout &&
        (!piece || (!piece->handler_flags && piece->end==piece->entry_end)))
        *forward=forwarding_entry(target,bytes.first(n),bool(piece));
    --budget.targets;
    budget.active[depth]=target;
    const auto previous_cycles=budget.cycles;
    const auto previous_work=budget.instructions,previous_reviews=budget.reviews;
    const auto previous_dependencies=budget.dependencies;
    const bool possible_handler=!piece || !piece->win64_unwind || piece->entry_end!=piece->end ||
        piece->handler_flags || piece->handler || piece->handler_data;
    InputTransfer probe(image,bytes.first(n),target,extent,budget,depth,layout ? &*layout : nullptr,
                inferred_leaf,shared,possible_handler);
    auto result=probe.run();
    // The independent caller/entry checks also need the veto. Without
    // it, a normal return on the other arm can re-admit the same prefix.
    if (!depth && !image.sysv_abi() && !layout && probe.computed_exit && probe.unknown_jump)
        result.inputs.open_dispatch=true;
    if (!depth && !probe.deferred_inputs.empty() && !result.inputs.resolved)
        for (const auto &move:probe.deferred_inputs) {
            const auto i=win64_abi.ordinal(move.source);
            if (i>=0 && !probe.reads[move.source] && !(probe.observed_moves&(1u<<move.source)))
                result.inputs.deferred_moves|=static_cast<std::uint8_t>(1u<<i);
        }
    if (result.inputs.stack_conflict) return result;
    if (probe.unsupported_vectors) return {CallInputs{.unsupported_vectors=true}};
    if (probe.reused_slot_vectors) {
        if (!probe.verify_reuse(result.inputs)) return {CallInputs{.unsupported_vectors=true}};
        result.inputs.reused_slot_vectors=probe.reused_slot_vectors;
        return result;
    }
    if (!depth && !image.sysv_abi() && !result.inputs.resolved && !result.inputs.encoded &&
        !result.inputs.trial && !result.inputs.caller_trial && piece && piece->win64_unwind &&
        piece->entry_end==piece->end)
        probe.revise_context(budget);
    else if (!depth && result.inputs.trial.stack[0] && !result.inputs.encoded &&
             piece && piece->win64_unwind && piece->entry_end==piece->end)
        budget.refine_stack(probe.stack_use(budget.stack_use),true);
    result.deferred_stop=probe.deferred_stop && !probe.input_conflict && !probe.inconsistent_decode &&
        !probe.displaced && !probe.return_storage && !probe.indirect_return_storage && !probe.unknown_jump &&
        (!depth || probe.normal_exit);
    // A plain C symbol supplies no argument count. Require independent
    // physical closure. A read-free direct tail is admissible only after
    // its child proved the same stack bound. Caller setup is checked later.
    const bool plain=!layout && !raw->primary.starts_with("_Z") &&
        std::ranges::all_of(raw->primary,[](unsigned char c) {
            return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') || c=='_';
        });
    if (!depth && !image.sysv_abi() && !shared && plain && !result.inputs.count &&
        !result.inputs.trial && !result.inputs.encoded && !result.inputs.unresolved &&
        !result.inputs.stack[0] && !probe.inconsistent_decode && !probe.exhausted && !budget.cycles &&
        probe.physical_ready && !probe.uncertain_flow && !probe.rejected_flow && !probe.incomplete &&
        !probe.scalar_vectors && !probe.pending_vectors && !probe.stored_inputs && !probe.returned_inputs &&
        !probe.displaced && !probe.frontier && !probe.addressed_slots && !probe.reused_homes &&
        !probe.stack_argument_address && !probe.stack_bytes && !probe.written_slots &&
        !probe.require_home && !probe.scratch_homes && !probe.return_storage && !probe.indirect_return_storage &&
        std::ranges::none_of(InputTransfer::win,[&](auto reg){return probe.reads[reg]!=0;}) &&
        (result.closed_return || (!piece && probe.normal_exit && !probe.tail_transfer &&
          result.inputs.resolved && result.inputs.closed_stack && !probe.inherited_result &&
          !probe.partial_rax_exit)) &&
        n==extent && image.readonly_section(target,n,true) && image.loader_unchanged(target,n)) {
        result.inputs.empty_trial=true;
        result.inputs.closed_stack=true;
    }
    if (!depth && !image.sysv_abi() && !shared && (raw->primary.empty() || (layout && !layout->count)) &&
        piece && piece->win64_unwind && piece->entry_end==piece->end &&
        !result.inputs.count && !result.inputs.trial && !probe.input_conflict &&
        !probe.inconsistent_decode && !probe.exhausted && !budget.cycles && n==extent &&
        image.readonly_section(target,n,true) && image.loader_unchanged(target,n)) {
        if (!possible_handler && !probe.normal_exit && n<=256 && (probe.empty_terminal() ||
            ((probe.rejected_flow || probe.exit_seen) && empty_terminal_wrapper(probe))))
            result.inputs.empty_trial=true;
        // A nested C++ name can describe either a free function or a
        // method. No consumed entry position supports an empty list
        // only at an independently checked caller. Keep any implicit
        // receiver possible for all other sites and for nested probes.
        else if (probe.physical_ready && !probe.uncertain_flow && !probe.unknown_jump &&
            (probe.normal_exit || (probe.exit_seen && (probe.open_tail || probe.direct_tail))) &&
            (!possible_handler || (piece->handler && piece->handler_data && !probe.shared_stack &&
             !probe.forwarded32 && !probe.forwarded64 && !probe.addressed_slots && !probe.rejected_flow)) &&
            !probe.return_storage && !probe.indirect_return_storage &&
            !probe.self_call && !probe.stack_argument_address && !probe.stack_bytes && !probe.written_slots &&
            !probe.pending_vectors && !probe.scalar_vectors && !probe.require_home && !probe.scratch_homes &&
            !probe.reused_homes && !probe.padded_fallthrough && !probe.stored_inputs && !probe.returned_inputs &&
            !probe.displaced && std::ranges::none_of(InputTransfer::win,[&](auto reg){return probe.reads[reg];})) {
            // An explicit void parameter list can still have a
            // receiver or result pointer in the first ordinal. An
            // additional hidden ordinal would need the first one
            // too. The direct, stored, returned and forwarded RCX
            // checks exclude that case. Keep every ordinal for an
            // anonymous body until onward transfers are checked.
            const auto possible=layout && !layout->count ?
                (1u<<InputTransfer::win[0]) : probe.initial_args;
            if (probe.normal_exit && !probe.open_tail && !probe.direct_tail &&
                !(probe.frontier&possible)) {
                result.inputs.empty_trial=true;
                result.inputs.closed_stack=true;
                result.inputs.audit_empty_vectors=probe.deferred_vectors && !layout && !result.inputs.resolved;
            } else if (!probe.forwarded32 && !probe.forwarded64 && !probe.addressed_slots &&
                       !probe.rejected_flow && !result.inputs.resolved && !result.inputs.encoded) {
                if (layout && layout->optional_object) result.inputs.receiver_trial=true;
                else result.inputs.empty_peers=true;
            }
        }
    }
    if (!depth && !image.sysv_abi() && !shared && !result.inputs.count &&
        result.inputs.closed_stack && (result.inputs.resolved || result.inputs.empty_trial) &&
        (probe.normal_exit || (result.closed_return && probe.verified_tail)) &&
        !probe.inherited_result && !probe.uncertain_flow && !probe.returned_inputs &&
        probe.all_tails_fresh && !(probe.unknown_result_call && probe.returns_call_result) &&
        !probe.input_conflict && !probe.partial_rax_exit && !probe.open_tail &&
        (!probe.direct_tail || result.closed_return) &&
        !probe.inconsistent_decode && !probe.exhausted)
        result.inputs.fresh_result=true;
    if (!depth && !image.sysv_abi() && !layout && !result.inputs.count && !result.inputs.trial &&
        !result.inputs.stack[0] && !result.inputs.encoded && probe.normal_exit && probe.frame_only &&
        probe.inherited_bytes && !probe.terminal_import && !probe.open_tail && !probe.direct_tail) {
        result.inputs.ambiguous_empty=true;
        result.inputs.fresh_result=false;
    }
    // Even an anonymous leaf with an indirect exit may have a definite
    // memory read before any branch. Pass only that positive witness,
    // never its open register bank or the suffix of its stack.
    if (probe.entry_deref && !image.sysv_abi() && !shared && !layout && !result.inputs.resolved &&
        !probe.input_conflict && !probe.inconsistent_decode && !probe.exhausted &&
        probe.normal_exit && (inferred_leaf || !possible_handler) &&
        image.readonly_section(target,n,true))
        result.entry_deref=probe.entry_deref&probe.initial_args;
    probe.graph=nullptr;
    probe.body.reset();
    if (depth==1 && probe.deferred_scalar && !layout && !shared && !probe.inconsistent_decode &&
        !result.inputs.resolved && (!probe.stack_bytes || !possible_handler)) {
        // Keep late checks of an XMM helper out of the caller's shared
        // instruction budget. Only a complete, independently proved
        // register bank may replace the original partial observations.
        Budget local{budget,192};
        local.active=budget.active;
        auto retry=std::make_unique<InputTransfer>(image,bytes.first(n),target,extent,local,depth,
                                          nullptr,inferred_leaf,false,possible_handler);
        retry->scalar_helper=true;
        auto candidate=retry->run();
        const auto &more=candidate.inputs;
        bool compatible=more.resolved && more.vectors && !more.unresolved && !more.required &&
            !candidate.stack_bytes && !probe.stack_bytes && !local.cycles && !local.dependencies;
        for (unsigned i=0;i<result.inputs.count && compatible;++i) {
            const auto width=result.inputs.bits[i];
            if (width && ((more.vectors&(1u<<i)) || more.bits[i]!=width)) compatible=false;
        }
        if (compatible) result=candidate;
        else if (!local.cycles) retry->retain_scalar_uses(result);
    }
    if (forward && !*forward && !depth && probe.stack_tail && probe.stack_tail!=UINT32_MAX &&
        !layout && !shared && !possible_handler && !probe.self_call && !probe.unknown_jump &&
        !probe.input_conflict && !probe.inconsistent_decode && !probe.uncertain_flow &&
        !probe.return_storage && !probe.indirect_return_storage && !probe.stack_argument_address &&
        !probe.written_slots && !probe.stack_overwrite && !probe.require_home &&
        !probe.scalar_vectors && !probe.pending_vectors &&
        !(probe.high_reads&~probe.low_reads) && probe.normal_exit && probe.open_tail &&
        probe.stack_bytes && result.inputs.count==4 && !result.inputs.unresolved &&
        std::all_of(result.inputs.bits.begin(),result.inputs.bits.begin()+4,[](auto n){return n!=0;}))
        budget.stack_tail=probe.stack_tail;
    bool reusable=true;
    unsigned reserve=0;
    // A nested helper can spend the shared allowance before a short
    // outer function reaches its last return. Finish a bounded helper
    // or the interrupted root using only children already checked in
    // this tree. Do not open another tree or spend a sibling's budget.
    if ((depth==1 || (!depth && !budget.instructions)) && !image.sysv_abi() &&
        result.inputs.bounded_body && probe.exhausted &&
        !probe.input_conflict && !probe.rejected_flow && !probe.inconsistent_decode &&
        (previous_dependencies!=budget.dependencies || (depth==1 && !shared && probe.uses_fixed_import)) &&
        !layout && n==extent && !inferred_leaf) {
        Budget local{budget,Budget::instruction_limit};
        local.active=budget.active;
        // A child with only fixed imports has no unresolved
        // descendants. Let it finish on its own as well, without
        // consulting siblings or changing what the cache can reuse.
        const bool independent=previous_dependencies==budget.dependencies;
        if (!independent) {
            local.closed=budget.closed;
            local.count=budget.count;
        }
        auto retry=std::make_unique<InputTransfer>(image,bytes.first(n),target,extent,local,depth,
                                          nullptr,false,false,possible_handler);
        retry->refine=true;
        retry->remaining=InputTransfer::refined_steps;
        const auto more=retry->run();
        if (more.inputs.stack_conflict) return more;
        if (more.inputs.resolved && !more.inputs.bounded_body && !retry->uncertain_flow &&
            !retry->input_conflict && !retry->unknown_jump && !local.cycles &&
            more.inputs.count==result.inputs.count && more.inputs.bits==result.inputs.bits &&
            more.inputs.vectors==result.inputs.vectors && !(result.stack_bytes&~more.stack_bytes) &&
            (!independent || (!local.dependencies && !retry->incomplete && retry->normal_exit))) result=more;
    }
    // A local dispatch in a helper can look like an opaque tail that
    // consumes all untouched arguments. Check that table in isolation.
    // Do not spend sibling allowances or replace previously established
    // reads if any arm is missing, leaves the body or needs another call.
    if (depth==1 && probe.can_refine && !result.inputs.resolved && !probe.inconsistent_decode &&
        !probe.input_conflict && budget.instructions && previous_dependencies==budget.dependencies) {
        Budget local{budget,budget.instructions};
        local.active=budget.active;
        auto retry=std::make_unique<InputTransfer>(image,bytes.first(n),target,extent,local,depth,
            layout ? &*layout : nullptr,inferred_leaf,shared,possible_handler);
        retry->local_tables=true;
        const auto more=retry->run();
        reusable=local.instructions!=0;
        if (more.inputs.resolved && !retry->incomplete && !retry->unknown_jump &&
            !retry->dispatches.empty() && !local.dependencies) {
            // A successful replay consumes the ordinary credits instead.
            std::swap(budget.instructions,local.instructions);
            result=more;
        } else {
            result.limited=!reusable || retry->exhausted;
            reserve=budget.instructions-local.instructions;
        }
    }
    // Only a verified cleanup table permits a replay of the local
    // exceptional edges. A throw can lie outside every protected call.
    // Its position alone says nothing about other paths into a cleanup.
    if (probe.needs_cleanups && piece && piece->win64_unwind && piece->entry_end==piece->end &&
        n==extent && (!result.inputs.resolved || result.inputs.alternatives || result.inputs.corroborate)) {
        const auto paths=ExceptionRootScan(image).get(*piece,false);
        if (paths.gnu_roots && paths.cleanup_only && !paths.paths.empty()) {
            Budget work{budget,Budget::instruction_limit,Budget::target_limit};
            work.active[0]=target;
            auto retry=std::make_unique<InputTransfer>(image,bytes.first(n),target,extent,work,0,
                layout ? &*layout : nullptr,false,shared,true);
            retry->cleanups=&paths;
            retry->refine=true;
            retry->remaining=InputTransfer::refined_steps;
            const auto more=retry->run();
            if (more.inputs.stack_conflict) return more;
            if (retry->cleanup_unwinds && (retry->input_conflict || retry->inconsistent_decode ||
                retry->uncertain_flow || retry->unknown_jump || retry->open_tail || more.inputs.trial!=result.inputs.trial))
                result.inputs.trial={};
            if (retry->cleanup_unwinds && !retry->uncertain_flow && !retry->input_conflict &&
                !retry->unknown_jump && !retry->open_tail && !retry->inconsistent_decode &&
                (more.inputs.resolved || (!result.inputs.resolved && more.inputs.caller_trial)) &&
                !more.inputs.bounded_body) return more;
        }
    }
    // A resolved prefix can still require a straight-line caller because
    // its stack and vector proof stopped at the work limit. Finish that
    // proof once per target, using the same state merging as other misses.
    // Never lengthen a speculative leaf or a nested probe.
    const bool finish_prefix=!depth && !layout && !inferred_leaf && !shared && n==extent &&
        result.inputs.bounded_body && probe.exhausted && !probe.rejected_flow &&
        !probe.unknown_jump && !probe.indirect_return_storage;
    // Anonymous functions can exhaust the worklist or lose a middle
    // argument if an earlier helper spends the last target allowance.
    bool forwarded_gap=false;
    if (!depth && !layout && !image.sysv_abi() && !inferred_leaf && !budget.targets &&
        probe.normal_exit && !probe.uncertain_flow && !probe.indirect_return_storage && !probe.unknown_jump)
        for (unsigned i=0;i<result.inputs.count;++i)
            if (!result.inputs.bits[i] && (probe.displaced&(1u<<probe.slots[i]))) forwarded_gap=true;
    // A nested probe may have used up the shared allowance before
    // the outer function reached its own epilogue. Only a retry with
    // a proven layout can replace the original observations.
    const bool helper_cutoff=!budget.instructions && probe.remaining;
    const bool observed=probe.exhausted && result.inputs.count && !probe.rejected_flow &&
        !probe.indirect_return_storage && !inferred_leaf &&
        std::all_of(result.inputs.bits.begin(),result.inputs.bits.begin()+result.inputs.count,
                    [](unsigned width){return width!=0;});
    // Reaching the first return can take many visits to the same code
    // with different live inputs. Only enlarge the existing retry for an
    // unresolved, contiguous prefix in one verified runtime function.
    const bool replayable=!depth && probe.exhausted && !result.inputs.resolved && !shared &&
        !image.sysv_abi() && !inferred_leaf && piece && piece->entry_end==piece->end &&
        !probe.unknown_jump && extent<=InputTransfer::retry_limit && bytes.size()>=extent &&
        image.readonly_section(target,extent,true) && (n==extent || image.contiguous_code(target,extent));
    const bool replay=observed && replayable && !layout && !result.inputs.caller_trial;
    // A stack read survives a cutoff even if a mixed register layout has
    // no usable integer prefix. Let it request the same single, bounded
    // replay. Never use the interrupted walk as a complete signature.
    const bool stack_replay=replayable && probe.stack_bytes &&
        !probe.indirect_return_storage && !probe.stack_argument_address;
    const bool retry_prefix=observed && (probe.normal_exit || helper_cutoff || replay);
    const bool verify_outgoing=(probe.merged_outgoing&probe.consumed_outgoing)!=0;
    const bool missed=!result.inputs.resolved &&
        (probe.can_refine || (layout && probe.exhausted) || retry_prefix || forwarded_gap || verify_outgoing);
    // A helper can spend the last instruction before the outer body
    // uses a saved XMM input or fills a gap in its GPR prefix. This
    // permits the same single replay as a typed XMM bank, never an
    // extra pass or a replacement for an existing caller trial.
    const auto pending=probe.pending_vectors&~probe.scalar_vectors;
    const bool typed=probe.scalar_vectors && !pending;
    // Keep path exhaustion separate. Let the existing retry for
    // repeated helpers finish first when it has a register prefix.
    const bool interrupted=helper_cutoff && probe.arrivals.rows.size()<InputTransfer::initial_paths &&
        !result.inputs.trial && !result.inputs.caller_trial && (!budget.repeated || !result.inputs.count) &&
        (pending || result.inputs.count>=2);
    const bool scalar_replay=replayable && !layout && !probe.stack_bytes && !missed && !finish_prefix &&
        (typed || interrupted) && !(probe.scalar_vectors&~probe.typed_vectors) && !probe.indirect_return_storage &&
        !probe.stack_argument_address && !probe.rejected_flow && !probe.self_call &&
        !probe.direct_tail && !probe.open_tail;
    // A call result that might alias a destination is not a confirmed
    // echo. Finish the body once to look for an independent return. The
    // original risk must survive the replay and pass scalar_trial there.
    const bool return_replay=replayable && !layout && !missed && !result.inputs.trial &&
        !result.inputs.caller_trial && probe.indirect_return_storage && probe.normal_exit &&
        !probe.returned_inputs && !probe.return_entry_pointer && !probe.rejected_flow &&
        !probe.stack_argument_address && !probe.self_call && !probe.direct_tail && !probe.open_tail &&
        (probe.stack_bytes || (typed && !(probe.scalar_vectors&~probe.typed_vectors)));
    // A register jump in the short window may be a local switch with
    // cases beyond that window. Only replay a single mapped runtime
    // function within the existing cap. No larger nested probes.
    const bool table_replay=probe.computed_exit && n<extent && !depth && !layout && !shared && !inferred_leaf &&
        !result.inputs.resolved && !probe.indirect_return_storage && !probe.stack_argument_address &&
        extent<=InputTransfer::retry_limit && bytes.size()>=extent && piece && piece->entry_end==piece->end &&
        image.readonly_section(target,extent,true) && image.contiguous_code(target,extent);
    if (!depth && !image.sysv_abi() &&
        (finish_prefix || missed || stack_replay || scalar_replay || table_replay || return_replay) &&
        !probe.input_conflict && !probe.inconsistent_decode && !probe.return_storage) {
        Budget extra{budget,Budget::instruction_limit,Budget::target_limit};
        extra.coalesce=budget.coalesce;
        std::optional<InputProbe> feasible;
        if (budget.guarded) extra.guarded=&feasible;
        extra.active[0]=target;
        // The ordinary retry has its own bounded allowance. Only carry
        // independent same-depth summaries, never the result of a probe
        // that depended on which other callees ran first.
        if (forwarded_gap) {
            for (unsigned i=0;i<budget.count;++i)
                if (budget.closed[i].level) extra.closed[extra.count++]=budget.closed[i];
            if (!extra.count) return result;
            extra.inherited=extra.count;
        }
        // Complete a prefix in a read-only runtime frame. Learning
        // a return width must not shorten an existing retry, even in
        // the presence of a handler. Later paths may still use a slot.
        const bool whole=replay || stack_replay || scalar_replay || table_replay || return_replay ||
            (finish_prefix && ((!possible_handler && image.readonly_section(target,extent,true)) ||
                               (observed && probe.derived_width)));
        auto extended=std::make_unique<InputTransfer>(image,bytes.first(whole ? extent : n),target,extent,extra,0,
                                              layout ? &*layout : nullptr,inferred_leaf,shared,possible_handler);
        extended->refine=true;
        // Keep the same shared allowance for nested calls. Further visits
        // can only reuse known helpers or leave the transfer open.
        extended->remaining=InputTransfer::refined_steps;
        if (whole) {
            extended->path_limit=InputTransfer::max_paths;
            extended->remaining*=4;
        }
        // Only a bounded root with a normal return can extend its
        // existing retry if the indirect jump proves to be a local table.
        extended->dispatch_replay=!whole && probe.can_refine && probe.unknown_jump && probe.normal_exit &&
            !layout && !shared && !inferred_leaf && !probe.open_tail && !probe.self_call &&
            !probe.indirect_return_storage && !probe.return_entry_pointer && !probe.stack_argument_address &&
            piece && piece->entry_end==piece->end && n==extent && extent<=InputTransfer::retry_limit &&
            image.readonly_section(target,extent,true);
        if (verify_outgoing) extended->consumed_outgoing=~StackMask{};
        auto more=extended->run();
        if (more.inputs.stack_conflict) return more;
        // A work cutoff cannot close a prototype. Keep a single object
        // read available to an independently checked caller if both
        // walks agree and the other GPRs die before use on every path.
        if (finish_prefix && whole && !possible_handler && piece && piece->win64_unwind &&
            piece->entry_end==piece->end && result.inputs.count==1) {
            constexpr auto first=1u<<InputTransfer::win[0];
            constexpr WinCallTrial single{.bits={64},.site_only=true};
            const auto observed=[&](const InputTransfer &walk,const CallInputs &inputs) {
                return inputs.bounded_body && inputs.resolved && inputs.count==1 && inputs.bits[0]==64 &&
                    !inputs.trial && !walk.budget.cycles && !walk.self_call && !walk.tail_transfer &&
                    !walk.unknown_jump && (walk.prior_contents&first) && walk.physical_candidate()==single;
            };
            if (observed(probe,result.inputs) && observed(*extended,more.inputs) &&
                !(probe.initial_args&~(first|extended->killed_before_read(0)))) more.inputs.trial=single;
        }
        if (piece && piece->win64_unwind && piece->entry_end==piece->end && !result.inputs.resolved &&
            !result.inputs.trial && !result.inputs.encoded && !result.inputs.caller_trial)
            extended->revise_context(budget,!extra.cycles);
        else if (budget.stack_use && result.inputs.trial.stack[0])
            budget.refine_stack(extended->stack_use(budget.stack_use),!extra.cycles);
        if (return_replay) {
            if (!more.inputs.trial || extra.cycles || extended->uncertain_flow || extended->exhausted ||
                extended->unknown_jump || extended->bounded_callee || extended->self_call ||
                extended->open_tail || extended->direct_tail || !extended->normal_exit ||
                extended->returned_inputs || extended->return_entry_pointer ||
                (probe.indirect_return_storage&~extended->indirect_return_storage)) return result;
            // A read of the upper dword alone still cannot corroborate
            // a qword, even if the later arm proves a scalar return.
            const auto &widths=more.inputs.trial.stack;
            for (unsigned i=0;i<widths.size() && widths[i];++i)
                if (StackMask::bytes(8*i,widths[i]/8)&~more.stack_bytes) return result;
        }
        if (table_replay) {
            // A computed exit, missing arm or late edge into a guard
            // cannot supply a layout. Keep a prior caller-only trial if
            // the complete walk observed exactly the same input bank.
            if (extended->dispatches.empty()) return result;
            if (extended->unknown_jump || extended->uncertain_flow || extended->inconsistent_decode ||
                extended->input_conflict || !extended->normal_exit || extra.cycles || extended->exhausted ||
                (!more.inputs.resolved && !more.inputs.trial)) {
                if (result.inputs.trial && !extended->retains_window_trial(probe,result.inputs.trial))
                    result.inputs.trial={};
                return result;
            }
        }
        if (result.inputs.open_dispatch && !extended->dispatches.empty() &&
            !extended->unknown_jump && !extended->uncertain_flow && !extended->inconsistent_decode &&
            !extended->input_conflict && !extended->exhausted && !extra.cycles &&
            (more.inputs.resolved || more.inputs.trial || more.inputs.caller_trial))
            result.inputs.open_dispatch=false;
        if (scalar_replay && !typed) {
            // A copy alone is no scalar proof. Require an actual typed
            // use on replay. An integer-only gap needs a closed layout.
            const auto &input=more.inputs;
            if (extended->input_conflict || extended->inconsistent_decode || extra.cycles ||
                (pending&~extended->typed_vectors) ||
                (!input.stack[0] && !input.vectors && !input.trial.stack[0] && !input.trial.vectors &&
                 (!input.resolved || input.bounded_body || input.trial))) return result;
        }
        if (budget.guarded) *budget.guarded=std::move(feasible);
        budget.repeated|=extra.repeated;
        // A retry supersedes the original tentative layout even when
        // the ordinary summary must retain its earlier physical prefix.
        // A new trial must preserve every observed class, lane and byte.
        if (result.inputs.trial && !extended->same_dispatch_inputs(probe,result.inputs.trial)) {
            // A deeper walk can expose an ambiguous result buffer and
            // withdraw the provisional layout. Only retain a new physical
            // witness if it includes every earlier input in the same bank.
            if (!extra.cycles && !more.inputs.resolved && !more.inputs.encoded && !more.inputs.trial &&
                !more.inputs.caller_trial && !more.inputs.empty_trial && piece && piece->win64_unwind &&
                piece->entry_end==piece->end && !extended->unknown_jump && !extended->self_call &&
                !(probe.stack_bytes&~more.stack_bytes)) {
                const auto now=extended->physical_candidate();
                const auto floating=now.stack[0] ? extended->stack_scalars.mask(now.stack) : 0u;
                if (now && Budget::covers(now,result.inputs.trial) && !(result.inputs.stack_floating&~floating))
                    budget.include(now,static_cast<std::uint16_t>(floating));
            }
            // The independent replay found a route that can pass a
            // different argument bank. Do not reintroduce the discarded
            // trial through the less restrictive site projection.
            if (extended->unknown_jump || extended->inconsistent_decode || extra.cycles)
                budget.stack_use={};
            result.inputs.trial={};
        }
        const auto &trial=more.inputs.trial;
        if (trial && !extra.cycles && !extended->input_conflict && !extended->inconsistent_decode &&
            !(probe.stack_bytes&~more.stack_bytes) && !(probe.scalar_vectors&~trial.vectors)) {
            bool compatible=true;
            for (unsigned i=0;i<4;++i) {
                const auto bits=probe.reads[probe.slots[i]];
                if (bits && ((trial.vectors&(1u<<i)) || trial.bits[i]<bits)) compatible=false;
                if (probe.scalar_reads[i] && (!(trial.vectors&(1u<<i)) || trial.bits[i]!=probe.scalar_reads[i]))
                    compatible=false;
            }
            if (compatible) {
                result.inputs.trial=trial;
                // A later path can reach the first numeric use or
                // expose a conflict. Keep the replay's types with its
                // exact widths instead of combining two observations.
                if (trial.stack[0]) result.inputs.stack_floating=more.inputs.stack_floating;
                // Finishing a loop can still leave an opaque helper.
                // A mixed bank needs its peers until the full layout
                // is established independently by the replay.
                if (scalar_replay) result.inputs.trial.peers=true;
                // The refined walk can reach a later stack read after
                // the original ran out of helper work. Keep its exact
                // byte mask with the trial for the next consistency check.
                result.stack_bytes|=more.stack_bytes;
            }
        }
        // Keep the physical observations and the caller checks. A
        // second pass over a possible result buffer cannot certify
        // a signature for the benefit of a nested inspection.
        if (return_replay) return result;
        if (stack_replay || scalar_replay || table_replay) {
            // scalar_layout already requires a contiguous positional
            // layout, a real return and closed transfers. Every earlier
            // byte read and every observed register must survive as well.
            if (!more.inputs.resolved || (stack_replay && !more.inputs.stack[0]) || more.inputs.unresolved ||
                extra.cycles || extended->exhausted || extended->inconsistent_decode ||
                (probe.stack_bytes&~more.stack_bytes) || (probe.scalar_vectors&~more.inputs.vectors))
                return result;
            for (unsigned i=0;i<4;++i) {
                const auto bits=probe.reads[probe.slots[i]];
                if (bits && ((more.inputs.vectors&(1u<<i)) || more.inputs.bits[i]<bits)) return result;
                // A declaration can already identify an XMM position
                // before the first actual lane read supplies its width.
                if (probe.scalar_reads[i] && more.inputs.bits[i]!=probe.scalar_reads[i]) return result;
            }
            return more;
        }
        if (replay) {
            // An unvisited exit might consume a wider value, an incoming
            // stack slot or a hidden return pointer. A second cutoff is
            // not evidence for the short answer.
            // A known tail transfer with an opaque destination is not a
            // closed signature. A matching prefix may still be passed to
            // the caller for its independent preparation check below.
            const bool register_trial=more.inputs.caller_trial && !more.inputs.resolved &&
                more.inputs.bits==result.inputs.bits && more.inputs.count==result.inputs.count;
            if (extended->uncertain_flow || extended->input_conflict || extended->inconsistent_decode ||
                (extended->unknown_jump && !register_trial) || extra.cycles || !extended->normal_exit ||
                more.inputs.bounded_body || more.inputs.count<result.inputs.count) return result;
            for (unsigned i=0;i<result.inputs.count;++i)
                if ((more.inputs.vectors&(1u<<i)) || more.inputs.bits[i]<result.inputs.bits[i]) return result;
            // A load after the original cutoff can establish an additional
            // integer input. With the whole frame checked, keep the longer
            // prefix for fresh_setup. It still cannot close its own suffix.
            if (more.inputs.caller_trial && more.inputs.closed_stack) return more;
        }
        if (finish_prefix) {
            if (extended->inconsistent_decode) return {};
            // A later read can widen an observed input. Never replace an
            // earlier GPR with a different class or a weaker observation.
            bool preserves=more.inputs.count>=result.inputs.count;
            for (unsigned i=0;i<result.inputs.count;++i)
                if ((more.inputs.vectors&(1u<<i)) || more.inputs.bits[i]<result.inputs.bits[i]) preserves=false;
            if (preserves && more.inputs.resolved && !extended->input_conflict &&
                !extended->unknown_jump && !extended->rejected_flow && !extra.cycles) return more;
            // A late stack input or an invalid path also invalidates the
            // short answer. Retain just the original positive evidence.
            result.inputs.resolved=false;
            result.inputs.bounded_body=false;
            return result;
        }
        if (forwarded_gap) {
            if (!more.inputs.resolved || more.inputs.count!=result.inputs.count) return result;
            for (unsigned i=0;i<result.inputs.count;++i)
                if (result.inputs.bits[i] && result.inputs.bits[i]!=more.inputs.bits[i]) return result;
            return more;
        }
        if (more.inputs.resolved || (more.inputs.caller_trial && !result.inputs.caller_trial &&
            ((!extended->dispatches.empty() && !extended->uncertain_flow) ||
             (more.inputs.bits==result.inputs.bits && more.inputs.count==result.inputs.count)))) return more;
    }
    if (depth && !result.inputs.resolved) result.limited|=probe.exhausted;
    if (depth && budget.cycles==previous_cycles) {
        const bool independent=!image.sysv_abi() && reusable && previous_dependencies==budget.dependencies &&
            budget.instructions && previous_work>budget.instructions;
        // A Budget and its retries share the same root. The intermediate
        // parent is the only other ancestor of a depth-two late query.
        const bool scoped=depth==2 && probe.used_late_helper;
        budget.remember(target,result,independent ? depth : 0,scoped ? budget.active[1] : UINT32_MAX);
        if (budget.nested && independent && !scoped)
            budget.nested->save(target,depth,previous_work-budget.instructions+reserve,
                                {result,budget.reviews-previous_reviews,reserve});
    }
    return result;
}

// Removing an infeasible edge can close a partial input layout. Keep
// the original observations unless the feasible projection proves at least
// the same live prefix. A shorter register trial also needs matching
// physical evidence from two distinct caller bodies.
CallInputs reconcile_guard(const Image &image,U32 target,const Budget &budget,
                           const InputProbe &initial,CallInputs result) {
    if (!budget.guarded || !*budget.guarded || budget.cycles || result.encoded || result.required || result.bounded_body ||
        (result.resolved && !result.stack[0] && (result.count<2 || result.vectors || result.unresolved)) ||
        (result.trial && !result.caller_trial) ||
        result.count>4 || image.sysv_abi()) return result;
    const auto &guarded=**budget.guarded;
    const auto &more=guarded.inputs;
    const auto &trial=more.trial;
    if (more.encoded || more.bounded_body || more.required ||
        (!more.resolved && !more.caller_trial && (!trial || trial.required))) return result;
    unsigned kept=result.count;
    if (result.resolved && !result.stack[0]) {
        // Only a closed projection can rule out a register that
        // appeared on an infeasible edge. Keep every surviving width.
        if (!more.resolved || more.corroborate || !more.count || more.count>=kept || more.stack[0] ||
            more.vectors || more.unresolved || trial || guarded.stack_bytes || initial.stack_bytes) return result;
        for (unsigned i=0;i<more.count;++i) if (more.bits[i]!=result.bits[i]) return result;
        return more;
    }
    if (result.caller_trial) {
        if (result.vectors || result.stack[0] || !more.caller_trial || !more.count ||
            more.count>=kept || !trial || !trial.peers || trial.required || trial.vectors || trial.stack[0])
            return result;
        const auto peers=win64_call_peers(image,target,&trial);
        if (!peers.supports(more.count) || !(peers.repeated&(1u<<more.count)) || peers.stack_seen) return result;
        kept=more.count;
    }
    if ((result.vectors^(trial ? trial.vectors : more.vectors))&((1u<<kept)-1)) return result;
    for (unsigned i=0;i<kept;++i)
        if (result.bits[i] && (trial ? trial.bits[i] : more.bits[i])!=result.bits[i]) return result;
    if (result.resolved) {
        // A shorter stack prefix requires a closed walk. Reject even
        // a conditional alternative, or a change of scalar width.
        if (!more.resolved || more.corroborate || trial || more.unresolved ||
            more.count!=result.count || !more.stack[0]) return result;
        for (unsigned i=0;i<more.stack.size();++i)
            if (more.stack[i] && more.stack[i]!=result.stack[i]) return result;
    } else if (initial.stack_bytes&~guarded.stack_bytes) return result;
    return more;
}

} // namespace

unsigned win64_leaf_window(const Image &image,U32 target,unsigned &work) {
    if (!work || image.symbols || image.runtime_piece(target) ||
        (image.has_entry() && image.pe.entry_rva==target) || abi_at(image,target).id!=AbiId::Win64) return 0;
    const auto n=std::min<std::size_t>(image.at(target,true).size(),512);
    const auto size=leaf_window(image,target,n,true,&work);
    if (!size || size>UINT32_MAX-target || !image.contiguous_code(target,size) ||
        !image.loader_unchanged(target,size)) return 0;
    return size;
}

bool verified_push_allocation(const Image &image,U32 base,U32 end,U32 next,int sp) {
    if (next<=base || next>end || next-base>21 || image.sysv_abi()) return false;
    const auto after=next-base;
    auto bytes=image.at(base,true);
    bytes=bytes.first(std::min<std::size_t>(end-base,bytes.size()));
    if (after>bytes.size()) return false;
    using Op=Image::FrameOp;
    std::array<Op,10> proof;
    unsigned count=0,seen=0;
    unsigned off=0;
    while (off<after) {
        Ins ins;
        Operand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(bytes.subspan(off,after-off),ins,ops)) return false;
        const bool start=!off;
        off+=ins.length;
        if (start && ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) continue;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || ins.operand_width!=64 ||
            ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        if (off==after) {
            if (ops[0].reg.value!=ZYDIS_REGISTER_RAX || sp!=-8*int(count)) return false;
            proof[count++]={Op::Allocate,off,0,8};
            break;
        }
        const auto id=gpr_number(ops[0].reg.value);
        if (id<0 || id==4 || !win64_nonvolatile_gpr(ops[0].reg.value) || (seen&(1u<<id)) || count>=8) return false;
        seen|=1u<<id;
        proof[count++]={Op::Push,off,static_cast<unsigned>(id),0};
    }
    if (seen&(1u<<5)) {
        Ins ins;
        Operand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (off<bytes.size() && intel_decoder().read(bytes.subspan(off),ins,ops) &&
            ins.operand_count_visible==2 && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[0].reg.value==ZYDIS_REGISTER_RBP &&
            ((ins.mnemonic==ZYDIS_MNEMONIC_MOV && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
              ops[1].reg.value==ZYDIS_REGISTER_RSP) ||
             (ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
              ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].mem.base==ZYDIS_REGISTER_RSP &&
              ops[1].mem.index==ZYDIS_REGISTER_NONE && !ops[1].mem.disp.value)))
            proof[count++]={Op::SetFrame,off+ins.length,5,0};
    }
    return count && image.matches_frame(base,end,std::span(proof).first(count));
}

bool verified_stack_descent(const Image &image,std::uint32_t target) {
    return !image.sysv_abi() && stack_helper(image,target,ProbeNeed::Descent);
}

bool verified_probe_body(const Image &image,std::uint32_t target,bool *saves_only) {
    if (saves_only) *saves_only=true;
    return stack_helper(image,target,ProbeNeed::Preserved,96,saves_only);
}

bool preserved_probe_call(const Image &image,U32 ip,U32 target,unsigned length) {
    if (image.sysv_abi()) return false;
    const auto own=image.runtime_piece(ip);
    if (!own || own->begin!=own->entry || ip-own->begin>=255 ||
        (target>=own->begin && target<own->end)) return false;
    const auto frame=image.fixed_stack_allocation(ip,true);
    return frame && frame->begin==own->begin && stack_helper(image,target,ProbeNeed::Preserved,length);
}

InputEncoding win64_site_encoding(const Image &image,U32 target) {
    const auto name=linkage_name(image,target);
    if (!name || !name->alternate.empty() || image.sysv_abi()) return {{},true};
    return input_encoding(image,target,name->primary);
}

// Two different member names may transport an unchanged receiver.
// Compare the whole qualified owner and exact argument spelling. A
// different prefix changes the meaning of substitution references.
// The symbols alone cannot disambiguate an aggregate-return shift.
bool win64_same_member_inputs(const Image &image,U32 caller,U32 target,
                              const CallInputs &in,unsigned &work) {
    if (work<2 || image.sysv_abi() || caller==target || !in.resolved || !in.encoded ||
        in.count<2 || in.count>4 || in.required!=1 || in.unresolved || in.vectors ||
        in.stack[0] || in.trial || in.bounded_body || in.alternatives ||
        image.vectorcall_entry(caller) || image.vectorcall_entry(target) ||
        image.go_code(caller) || (image.has_entry() && image.pe.entry_rva==caller)) return false;
    work-=2;
    const auto named=[&](U32 entry,MemberKey &key) {
        const auto name=linkage_name(image,entry);
        if (!name || !name->alternate.empty() || !name->primary.starts_with("_ZN")) return false;
        const auto sig=itanium_inputs(name->primary,false,4,nullptr,&key);
        if (!sig.layout || !sig.layout->qualified_member || sig.layout->count!=in.count ||
            sig.layout->floating || sig.incompatible || key.owner.empty()) return false;
        for (unsigned i=0;i<in.count;++i)
            if (!in.bits[i] || in.bits[i]!=sig.layout->bits[i]) return false;
        return true;
    };
    MemberKey a,b;
    if (!named(caller,a) || !named(target,b) || a!=b) return false;
    const auto plain=[&](const WinEntryReads &r) {
        return r.complete && r.normal && !r.conflict && !r.indexed && !r.escaped &&
            !r.returned_storage && !r.modified && !r.self_call && !r.untraced &&
            std::ranges::none_of(r.bytes,[](auto mask){return mask!=0;});
    };
    auto entry=cached_stack_reads(image,caller,work);
    if (!plain(entry)) return false;
    win64_forwarded_reads(image,entry,work);
    if (!work || entry.gpr[0] || entry.demanded[0] || (entry.saved_home&1) ||
        (entry.through&1) || entry.xmm[0]) return false;
    const auto body=cached_stack_reads(image,target,work);
    if (!plain(body) || body.through || body.gpr[0] || body.demanded[0] || body.xmm[0] ||
        (body.saved_home&1)) return false;
    for (unsigned i=1;i<in.count;++i) {
        const auto mask=(1u<<(in.bits[i]/8))-1;
        if (body.demanded[i]!=mask || entry.demanded[i]!=mask || body.xmm[i] || entry.xmm[i]) return false;
    }
    return true;
}

unsigned win64_matching_records(const Image &image,U32 caller,U32 target) {
    if (image.sysv_abi() || caller==target || image.vectorcall_entry(caller) ||
        image.vectorcall_entry(target) || image.go_code(caller)) return 0;
    const auto named=[&](U32 entry,RecordKeys &keys) {
        const auto name=linkage_name(image,entry);
        if (!name || !name->alternate.empty() || !name->primary.starts_with("_Z")) return false;
        constexpr unsigned capacity=static_cast<unsigned>(EncodedInputs{}.bits.size());
        const auto sig=itanium_inputs(name->primary,false,capacity,&keys);
        return sig.layout && !sig.incompatible && !sig.layout->optional_object;
    };
    RecordKeys a,b;
    if (!named(caller,a) || !named(target,b)) return 0;
    unsigned mask=0;
    for (unsigned i=0;i<a.size();++i) if (!a[i].empty() && a[i]==b[i]) mask|=1u<<i;
    return mask;
}

InputEncoding call_input_encoding(const Image &image,U32 target) {
    const auto name=linkage_name(image,target);
    auto result=name ? input_encoding(image,target,name->primary) : InputEncoding{{},true};
    // Callers of this interface only project register-only integers.
    if (!image.sysv_abi() && result.layout && result.layout->extended_win64()) return {{},true};
    return result;
}

struct Image::InputSummaries {
    // The full record and its proof cost have one lifetime. In
    // particular stack widths, bank conflicts and physical trials
    // cannot be truncated by a compact layout tag or a side-table miss.
    ImageSummary<CallInputs,13> roots;
    Budget::Cache nested;
    // The entry audit depends only on the body, never on a submission.
    ImageSummary<WinEntryReads,9> reads;
    std::array<std::unique_ptr<AbiBody>,8> bodies;
    std::mutex mutex;
};


static auto &input_cache(const Image &image) {
    std::call_once(image.inputs_once,[&]{image.input_summaries=std::make_shared<Image::InputSummaries>();});
    return *image.input_summaries;
}

AbiBody::AbiBody(FlowListing listing,FlowRange span,const ExceptionPaths *cleanups)
    : FlowListing(std::move(listing)),range(span) {
    if (!ops.empty() && !overlapping)
        graph.emplace(*this,cleanups ? cleanups->graph_edges() : nullptr,range);
}

void AbiBody::Return::operator()(AbiBody *p) const noexcept {
    std::unique_ptr<AbiBody> evicted(p);
    if (!cache) return;
    std::lock_guard lock(cache->mutex);
    auto &slots=cache->bodies;
    for (const auto &slot:slots) if (slot && slot->range==p->range) return;
    std::rotate(slots.begin(),slots.end()-1,slots.end());
    slots.front().swap(evicted);
}

// A writable callback cell describes an indirect transfer, never a
// resolved edge to its initial contents. Reject local destinations
// and indexed, narrowed, segmented or loader-owned cells.
bool AbiBody::callback_cell(const Image &image,FlowRange owner,U32 ip,const Ins &ins,const Operand &op) {
    if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || op.mem.base!=ZYDIS_REGISTER_RIP ||
        ins.address_width!=64 || op.size!=64 || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return false;
    const auto slot=xref::static_address(image,ip,ins,op);
    if (!slot || (*slot&7)) return false;
    const auto initial=xref::FilePointers(image).initial(*slot);
    return initial && (*initial<owner.start || *initial>=owner.end);
}

bool AbiBody::ordinary(const Image &image,bool check_indirect_exits,bool check_tables) const {
    if (!graph || resume || malformed || truncated || apx || !partial.empty() || !call_entries.empty() ||
        (!check_tables && !switches.empty()) || !jumps.empty() || switch_limited ||
        (!check_indirect_exits && std::ranges::any_of(ops,[](const auto &op){return op.flow==Flow::IndirectJump;})) ||
        std::ranges::any_of(graph->blocks,[&](const auto &b){
            return b.exit==FunctionCFG::Exit::Unresolved && (!check_indirect_exits ||
                b.last>=graph->instructions.size() || (graph->instructions[b.last].flow!=Flow::IndirectJump &&
                !(check_tables && graph->instructions[b.last].flow==Flow::Conditional)));
        }))
        return false;
    const auto piece=image.runtime_piece(range.start);
    return piece && piece->entry==range.start && piece->begin==range.start && piece->end==range.end &&
        piece->entry_end==piece->end && !piece->handler_flags && !piece->handler && !piece->handler_data;
}

AbiBody::Ptr AbiBody::read(const Image &image,FlowRange range,unsigned credit,LocalBody kind,
                           unsigned tables,const ExceptionPaths *cleanups) {
    // Direct, nested and interleaved discovery differ only at a
    // cutoff or an indirect exit. A leaf stops at the first call.
    const bool plain=!cleanups && kind!=LocalBody::Leaf;
    if (plain) {
        auto &cache=input_cache(image);
        std::lock_guard lock(cache.mutex);
        auto &slots=cache.bodies;
        for (auto it=slots.begin();it!=slots.end();++it) {
            if (!*it || (*it)->range!=range || (*it)->ops.size()>credit) continue;
            auto *body=it->release();
            std::rotate(it,it+1,slots.end());
            return {body,Return{image.input_summaries}};
        }
    }
    Ptr p(new AbiBody(discover_local_body(image,range,credit,tables,kind,cleanups),range,cleanups));
    if (plain && p->ops.size()<=win64_relay_limit && p->ordinary(image))
        p.get_deleter().cache=image.input_summaries;
    return p;
}

WinEntryReads cached_stack_reads(const Image &image,U32 target,unsigned &work) {
    if (!target || !work) return {};
    auto &cache=input_cache(image);
    // A helper prefix and a complete entry inspection have different
    // work limits, including for delayed switch arms. Neither result
    // may depend on which query populated the cache first.
    const auto allowance=std::min(work,win64_read_limit);
    if (const auto hit=cache.reads.find(target,allowance,work)) return *hit;
    const auto before=work;
    const auto reads=win64_stack_reads(image,target,work);
    if (allowance==win64_read_limit || allowance==win64_helper_limit ||
        allowance==win64_relay_limit)
        cache.reads.save(target,allowance,before-work,reads);
    return reads;
}

CallInputs scalar_import_inputs(std::string_view linkage) {
    CallEnd end=CallEnd::Returns;
    bool byte_character=false;
    const auto result=runtime_inputs(linkage,end,byte_character);
    return result.vectors ? result : CallInputs{};
}

CallInputs fixed_win64_import_inputs(std::string_view linkage,WinImportResult *kind,unsigned outgoing_slots) {
    const auto result=runtime_probe(linkage,kind);
    if (result.closed_return) return result.inputs;
    if (!outgoing_slots || !result.stack_bytes || result.stack_bytes.slots()>outgoing_slots ||
        !result.inputs.resolved || !result.inputs.encoded || result.end!=CallEnd::Returns) return {};
    if (kind) *kind=import_result(linkage.substr(linkage.find('!')+1));
    return result.inputs;
}

CallInputs guarded_win64_inputs(const Image &image,U32 target,WinImportResult &kind) {
    return guarded_transfer(image,target,&kind).inputs;
}

bool fixed_win64_rax_result(std::string_view linkage) {
    const auto result=runtime_probe(linkage);
    return result.closed_return && result.supplies_rax && !result.inputs.vectors;
}

CallInputs call_inputs(const Image &image,U32 target) {
    if (!target) return {};
    auto &cache=input_cache(image);
    // A top-level query owns up to four separate allowances: initial,
    // retry, stack-tail and forwarding. A hit spends the same consumed
    // units, including negative answers. It never enters a child's walk.
    const auto abi=image.sysv_abi() ? AbiId::SysV64 : AbiId::Win64;
    constexpr unsigned allowance=1+4*Budget::capacity;
    unsigned remaining=allowance;
    if (const auto hit=cache.roots.find(target,allowance,remaining,abi)) return *hit;
    unsigned paid=1;
    const auto publish=[&](const CallInputs &inputs) {
        // The cache is optional. A proof that cannot be replayed in this
        // allowance still answers the cold query at its full cost.
        if (paid<=allowance) cache.roots.save(target,allowance,paid,inputs,abi);
        return inputs;
    };
    Budget budget{image.sysv_abi() ? nullptr : &cache.nested};
    std::optional<InputProbe> feasible;
    budget.guarded=&feasible;
    U32 forward=0;
    const auto initial=inspect(image,target,budget,0,nullptr,&forward);
    auto result=initial.inputs;
    paid+=budget.spent();
    if (result.unsupported_vectors || result.stack_conflict) return publish(result);
    // Never change an already supported layout to make room for another
    // path. Require the retry to keep every observed slot and width.
    const bool child_stop=initial.deferred_stop && !budget.repeated && !initial.stack_bytes && !result.trial &&
        std::all_of(result.bits.begin(),result.bits.begin()+result.count,[](auto width){return width!=0;});
    if ((budget.repeated || child_stop) && !budget.cycles && !image.sysv_abi() &&
        !result.resolved && !result.caller_trial &&
        !result.encoded && !result.required && result.count && !result.vectors &&
        !(initial.stored&initial.returned&~initial.separate)) {
        // A helper may close only when its terminating arm consumes
        // ECX. Keep this alternate walk out of the shared nested cache.
        Budget retry{child_stop ? nullptr : budget.nested};
        retry.coalesce=budget.repeated;
        retry.check_child_stop=child_stop;
        const auto candidate=inspect(image,target,retry,0);
        paid+=retry.spent();
        const auto &more=candidate.inputs;
        if (more.stack_conflict) return publish(more);
        if (budget.context && retry.context)
            budget.include(retry.context,retry.context_floating,!retry.cycles);
        if (budget.stack_use || retry.stack_use)
            budget.refine_stack(retry.stack_use,!retry.cycles);
        // The retry can confirm both a forwarded read and a returned
        // pointer alias. Preserve them together as physical evidence,
        // without replacing an existing caller trial.
        const bool physical=more.entry_reads && !result.trial && !result.empty_trial &&
            !budget.stack_tail && !forward && more.count==result.count;
        bool fits=!retry.cycles && (more.resolved || more.caller_trial || physical) && !more.bounded_body &&
            !more.encoded && !more.required && !more.vectors && more.count>=result.count &&
            (!child_stop || (more.resolved && more.count==result.count && !more.unresolved &&
                            !more.stack[0] && !more.trial)) &&
            !(initial.stack_bytes&~candidate.stack_bytes);
        for (unsigned i=0;i<result.count;++i)
            if (result.bits[i] && more.bits[i]!=result.bits[i]) fits=false;
        for (unsigned i=0;i<result.stack.size();++i)
            if (result.stack[i] && result.stack[i]!=more.stack[i]) fits=false;
        if (fits) result=more;
        else if (retry.cycles || (initial.stack_bytes&~candidate.stack_bytes)) result.trial={};
        else if (more.trial!=result.trial) {
            // A shared helper may consume an argument only on one
            // pass. Keep identical physical layouts only, with the
            // stricter combined demand for fresh caller assignments.
            auto trial=more.trial;
            const auto gaps=trial.required|result.trial.required;
            trial.required=result.trial.required;
            // A read found on the retry can replace a relayed gap.
            // Keep the assignment requirement from either walk, and
            // allow forwarding only when both walks observed it.
            trial.relayed=static_cast<std::uint8_t>((trial.relayed&~gaps)|(result.trial.relayed&gaps));
            if (!trial.stack[0] || trial!=result.trial) result.trial={};
            else {
                result.trial.required|=more.trial.required;
                result.trial.relayed&=more.trial.relayed;
            }
        }
    }
    result=reconcile_guard(image,target,budget,initial,result);
    if (budget.stack_tail && !budget.cycles && !result.resolved && !result.encoded &&
        !result.trial && !result.vectors && !result.required && result.count==4 && !result.caller_trial) {
        // The wrapper consumed all four integer registers itself. A nested
        // probe may stop at a pointer-width stack load in the destination.
        // Only take the stack suffix of an independent root proof. Never
        // transfer its register widths or treat the candidate as closed.
        Budget check{&cache.nested};
        const auto dest=inspect(image,budget.stack_tail,check,0);
        paid+=check.spent();
        const auto &child=dest.inputs;
        const auto &trial=child.trial;
        const auto &stack=trial ? trial.stack : child.stack;
        if (!check.cycles && !child.encoded && !child.bounded_body && !child.required && !child.vectors &&
            (trial ? !trial.required && !trial.vectors : child.resolved && !child.unresolved) &&
            stack[0] && !(initial.stack_bytes&~dest.stack_bytes)) {
            std::copy_n(result.bits.begin(),4,result.trial.bits.begin());
            result.trial.stack=stack;
            result.trial.peers=true;
        }
    }
    if (forward && !result.stack[0] && !result.trial.stack[0] && !result.encoded) {
        // One additional root proof only. Do not follow a chain here
        // or turn a caller-specific trial into a complete summary.
        Budget check{&cache.nested};
        std::optional<InputProbe> projected;
        check.guarded=&projected;
        const auto dest=inspect(image,forward,check,0);
        paid+=check.spent();
        const auto inputs=reconcile_guard(image,forward,check,dest,dest.inputs);
        if (dest.stack_bytes && !check.cycles) {
            if (inputs.stack[0] && inputs.resolved && !inputs.encoded && !inputs.required &&
                !inputs.unresolved && !inputs.bounded_body && !inputs.trial && !inputs.alternatives)
                result=inputs;
            else
                result={}; // An observed suffix contradicts a register-only call.
        } else if (!check.cycles && !budget.cycles && !initial.stack_bytes &&
                   !result.resolved && result.count<=inputs.count && !result.caller_trial && !result.empty_trial &&
                   !result.trial && !result.required && !result.vectors && !result.bounded_body &&
                   inputs.resolved && inputs.count && !inputs.stack[0] && !inputs.vectors &&
                   !inputs.encoded && !inputs.required && !inputs.unresolved &&
                   !inputs.bounded_body && !inputs.trial && !inputs.alternatives && !inputs.corroborate) {
            // A direct jump without any setup also preserves the integer
            // register bank. Keep every observed position and width.
            bool same=true;
            for (unsigned i=0;i<result.count;++i)
                if (result.bits[i] && result.bits[i]!=inputs.bits[i]) same=false;
            if (same) result=inputs;
        }
    }
    if (budget.context && !result.resolved && !result.encoded && !result.trial &&
        !result.empty_trial && !result.caller_trial && !forward && !budget.cycles) {
        const auto &context=budget.context;
        // A later retry can widen a read or discover another position.
        // Never conceal the additional evidence behind the old prefix.
        bool fits=result.count<=4 && !(result.vectors&~context.vectors);
        for (unsigned i=0;fits && i<result.count;++i)
            if (result.bits[i] && (result.bits[i]>context.bits[i] ||
                ((context.vectors^result.vectors)&(1u<<i)))) fits=false;
        for (unsigned i=0;fits && i<result.stack.size();++i)
            if (result.stack[i]>context.stack[i]) fits=false;
        if (fits) {
            result.trial=context;
            result.stack_floating=budget.context_floating;
        }
    }
    // A second consistency check can withdraw an earlier trial.
    if (!result.trial.stack[0] && !result.stack[0]) result.stack_floating=0;
    if (budget.stack_use && !result.resolved && !result.trial && !result.encoded &&
        !result.caller_trial && !result.empty_trial && !result.bounded_body &&
        !forward && !budget.cycles && !result.alternatives) {
        const auto &use=budget.stack_use;
        bool compatible=result.count<=use.bits.size() && !(result.vectors&~use.vectors);
        for (unsigned i=0;compatible && i<result.count;++i)
            if (result.bits[i] && ((result.vectors^use.vectors)&(1u<<i) ||
                (use.bits[i] && result.bits[i]>use.bits[i]))) compatible=false;
        for (unsigned i=0;compatible && i<result.stack.size();++i)
            if (result.stack[i]>use.stack[i]) compatible=false;
        if (compatible) result.stack_use=use;
    }
    if (!image.sysv_abi() && !budget.cycles && (result.count ? result.caller_trial :
        budget.optional_void && !result.receiver_trial && !result.encoded))
        win64_check_suffix(image,target,result);
    return publish(result);
}
} // namespace dfa::native
