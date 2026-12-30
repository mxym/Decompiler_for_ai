#include "compiler_noise.hpp"

#include "../native_abi_frame.hpp"
#include "../native_elf.hpp"
#include "../native_function.hpp"
#include "../native_noreturn.hpp"
#include "../native_xref_decode.hpp"
#include <algorithm>
#include <array>

namespace dfa::native::display {
namespace {
using U32=std::uint32_t;
using Op=FunctionOp;
using Iter=decltype(FunctionCode::ops)::const_iterator;
constexpr auto unusual=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
    ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK;
constexpr unsigned max_saved_registers=8;
constexpr unsigned max_cookie_check_bytes=32;

bool plain(const Op &op) {
    return op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !(op.ins.attributes&unusual) &&
        !op.names && !op.non_branch_entry && !op.remote_label && !op.guard_end && !op.loop_head && !op.loop_latch;
}

bool adjacent(Iter a,Iter b,Iter end) {
    return b!=end && std::uint64_t(a->first)+a->second.ins.length==b->first;
}

bool reg(const ZydisDecodedOperand &operand,ZydisRegister value) {
    return operand.type==ZYDIS_OPERAND_TYPE_REGISTER && operand.reg.value==value;
}

bool two(const Op &op,ZydisMnemonic mnemonic) {
    return plain(op) && op.ins.mnemonic==mnemonic && op.ins.operand_count_visible==2;
}

bool preserved(const Image &image,ZydisRegister r) {
    const auto n=gpr_number(r);
    return n>=0 && ((image.sysv_abi() ? sysv64_abi : win64_abi).preserved_gpr()&(1u<<n));
}

bool push_or_pop(const Op &op,ZydisMnemonic mnemonic) {
    return plain(op) && op.ins.mnemonic==mnemonic && op.ins.operand_count_visible==1 &&
        op.ops[0].size==64 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
}

std::optional<unsigned> adjust(const Op &op,ZydisMnemonic mnemonic) {
    if (!two(op,mnemonic) || !reg(op.ops[0],ZYDIS_REGISTER_RSP) || op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        op.live_flags_after || op.ops[1].imm.value.u>INT_MAX || !op.ops[1].imm.value.u || op.ops[1].imm.value.u%8) return {};
    return static_cast<unsigned>(op.ops[1].imm.value.u);
}

bool is_return(const Op &op) {
    return plain(op) && op.ins.mnemonic==ZYDIS_MNEMONIC_RET && !op.ins.operand_count_visible;
}

struct FramePrefix {
    AbiFrame frame;
    std::array<ZydisRegister,max_saved_registers> saved{};
    unsigned count=0,allocation=0;
    bool rbp=false;
    Iter body;
};

FramePrefix prefix(const Image &image,Iter first,Iter end) {
    FramePrefix info{.body=first};
    auto it=first;
    while (it!=end && !it->second.incoming) {
        const auto &op=it->second;
        if (push_or_pop(op,ZYDIS_MNEMONIC_PUSH) && preserved(image,op.ops[0].reg.value)) {
            const auto r=op.ops[0].reg.value;
            const auto saved=std::span(info.saved).first(info.count);
            if (info.count==info.saved.size() || std::ranges::find(saved,r)!=saved.end()) break;
            info.saved[info.count++]=r;
            info.frame.sp-=8;
        } else if (info.count==1 && !info.rbp && info.saved[0]==ZYDIS_REGISTER_RBP &&
                   two(op,ZYDIS_MNEMONIC_MOV) && reg(op.ops[0],ZYDIS_REGISTER_RBP) && reg(op.ops[1],ZYDIS_REGISTER_RSP)) {
            info.rbp=true;
            info.frame.bp=info.frame.sp;
        } else if (const auto amount=adjust(op,ZYDIS_MNEMONIC_SUB)) {
            if (*amount>INT_MAX+info.frame.sp) return info;
            info.allocation=*amount;
            info.frame.sp-=int(*amount);
            info.body=std::next(it);
            if (!adjacent(it,info.body,end)) info.body=end;
            break;
        } else break;
        const auto next=std::next(it);
        info.body=next;
        if (!adjacent(it,next,end)) { info.body=end; break; }
        it=next;
    }
    return info;
}

Iter suffix(const FramePrefix &prefix,Iter ret,Iter first,Iter end) {
    auto it=ret;
    // LEAVE restores both coordinates when RBP was the sole saved register.
    if (prefix.rbp && prefix.count==1 && it!=first) {
        const auto prev=std::prev(it);
        const auto &op=prev->second;
        if (adjacent(prev,it,end) && !op.incoming && plain(op) && op.ins.mnemonic==ZYDIS_MNEMONIC_LEAVE &&
            op.ins.operand_width==64 && !op.ins.operand_count_visible) return prev;
    }
    for (unsigned i=0;i<prefix.count;++i) {
        if (it==first || it->second.incoming) return end;
        const auto prev=std::prev(it);
        const auto &op=prev->second;
        if (!adjacent(prev,it,end) || op.incoming || !push_or_pop(op,ZYDIS_MNEMONIC_POP) ||
            !reg(op.ops[0],prefix.saved[i])) return end;
        it=prev;
    }
    if (prefix.allocation) {
        if (it==first || !adjacent(std::prev(it),it,end)) return end;
        --it;
        if (it->second.incoming || adjust(it->second,ZYDIS_MNEMONIC_ADD)!=prefix.allocation) return end;
    }
    return it;
}

bool stable_frame(const Image &image,Iter it,const FramePrefix &frame,std::optional<int> cookie={}) {
    const auto &[ip,op]=*it;
    const auto &ins=op.ins;
    if (op.non_branch_entry || op.remote_label || op.incoming || ins.mnemonic==ZYDIS_MNEMONIC_PUSH ||
        ins.mnemonic==ZYDIS_MNEMONIC_POP || ins.mnemonic==ZYDIS_MNEMONIC_ENTER || ins.mnemonic==ZYDIS_MNEMONIC_LEAVE ||
        ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
        ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || op.no_return) return false;
    if (ins.meta.category==ZYDIS_CATEGORY_CALL &&
        ((frame.frame.sp+int(AbiDescriptor::word))%int(AbiDescriptor::alignment) ||
         (!image.sysv_abi() && frame.allocation<win64_abi.shadow))) return false;
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
    const auto src=image.at(ip,true);
    ZydisDecodedInstruction decoded;
    if (src.size()<ins.length || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,
        src.data(),ins.length,&decoded,scratch)) || decoded.length!=ins.length || decoded.mnemonic!=ins.mnemonic) return false;
    const auto overlaps=[](int at,unsigned size,int first,int last) {
        return at<last && std::int64_t(at)+size>first;
    };
    const auto saved_start=-int(8*frame.count);
    for (unsigned i=0;i<decoded.operand_count;++i) {
        const auto &v=scratch[i];
        // Only the standard implicit push of a return PC belongs to an
        // ordinary x64 call. Explicit operand use of SP stays visible.
        if (i>=decoded.operand_count_visible && ins.meta.category==ZYDIS_CATEGORY_CALL) continue;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto id=gpr_number(v.reg.value);
            if ((id==4 || (id==5 && frame.rbp)) && v.actions) return false;
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (v.mem.base!=ZYDIS_REGISTER_RSP && (!frame.rbp || v.mem.base!=ZYDIS_REGISTER_RBP)) {
            if (v.mem.index==ZYDIS_REGISTER_RSP || (frame.rbp && v.mem.index==ZYDIS_REGISTER_RBP) ||
                (cookie && !xref::static_address(image,ip,ins,v))) return false;
            if (cookie && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
            continue;
        }
        const int address=frame.frame.address(v);
        if (address==AbiFrame::none || v.mem.type==ZYDIS_MEMOP_TYPE_AGEN) return false;
        const auto length=std::max(1u,unsigned(v.size)/8);
        if (frame.count && overlaps(address,length,saved_start,0)) return false;
        if (cookie && overlaps(address,length,*cookie,*cookie+8)) return false;
    }
    return true;
}

bool contiguous(Iter first,Iter last,Iter end) {
    for (auto it=first;it!=last;++it)
        if (it==end || !adjacent(it,std::next(it),end)) return false;
    return true;
}

bool local_slot(const FramePrefix &frame,const ZydisDecodedOperand &operand) {
    const auto at=frame.frame.address(operand);
    return operand.size==64 && frame_slot(operand,64) && at>=frame.frame.sp && at<=-int(frame.count*8+8);
}

bool canary_tls(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==64 && v.mem.segment==ZYDIS_REGISTER_FS &&
        v.mem.base==ZYDIS_REGISTER_NONE && v.mem.index==ZYDIS_REGISTER_NONE && v.mem.disp.value==0x28;
}

bool scratch_register(const Image &image,const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==64 && gpr_number(v.reg.value)>=0 &&
        v.reg.value!=ZYDIS_REGISTER_RSP && !preserved(image,v.reg.value);
}

bool clobbered_before_use(Iter first,Iter last,ZydisRegister r) {
    const auto id=gpr_number(r);
    for (auto it=first;it!=last;++it) {
        const auto &op=it->second;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
        if ((two(op,ZYDIS_MNEMONIC_XOR) || two(op,ZYDIS_MNEMONIC_SUB)) &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size>=32 &&
            gpr_number(op.ops[0].reg.value)==id && reg(op.ops[1],op.ops[0].reg.value)) return true;
        // Other instructions can read the register implicitly. Only a
        // known MOV to the full lane supplies a single-step kill here.
        if (two(op,ZYDIS_MNEMONIC_MOV) && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.ops[0].size>=32 && gpr_number(op.ops[0].reg.value)==id) {
            const auto &src=op.ops[1];
            return (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)!=id) &&
                (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || (gpr_number(src.mem.base)!=id && gpr_number(src.mem.index)!=id));
        }
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_NOP) return false;
    }
    return false;
}

bool cookie_body(const Image &image,const FramePrefix &frame,Iter first,Iter check,int coord,ZydisRegister temp) {
    if (!clobbered_before_use(first,check,temp)) return false;
    for (auto it=first;it!=check;++it)
        if (!stable_frame(image,it,frame,coord) || it->second.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
    return true;
}

void hide(std::unordered_set<U32> &out,Iter begin,Iter end) {
    for (auto it=begin;it!=end;++it) out.insert(it->first);
}

bool linux_fail(const Image &image,Iter fail) {
    const auto &op=fail->second;
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !op.no_return || !plain(op) ||
        op.incoming!=1 || op.ins.operand_count_visible!=1) return false;
    const auto name=op.direct ? import_thunk_name(image,*op.direct) : import_target(image,fail->first,op.ins,op.ops[0]);
    if (name=="got:__stack_chk_fail" || name=="got:__stack_chk_fail@GLIBC_2.4") return true;
    // Sectionless ELF can still have a loader-verified import. Resolve only
    // the direct operand or the one terminal RIP-relative jump in the PLT.
    auto address=xref::static_address(image,fail->first,op.ins,op.ops[0]);
    if (op.direct) {
        auto ip=*op.direct;
        auto code=image.at(ip,true);
        constexpr std::array<std::uint8_t,4> endbr64={0xf3,0x0f,0x1e,0xfa};
        if (code.size()>=endbr64.size() && std::equal(endbr64.begin(),endbr64.end(),code.begin())) {
            ip+=static_cast<U32>(endbr64.size());
            code=code.subspan(endbr64.size());
        }
        ZydisDecodedInstruction jump;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (code.empty() || !intel_decoder().read(code,jump,v) || jump.mnemonic!=ZYDIS_MNEMONIC_JMP ||
            jump.operand_count_visible!=1 || v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || v[0].mem.base!=ZYDIS_REGISTER_RIP ||
            v[0].size!=64) return false;
        address=xref::static_address(image,ip,jump,v[0]);
    }
    return address && elf_relocation_name(image,*address,ElfBinding::FunctionImport)=="__stack_chk_fail";
}

bool linux_guard(const Image &image,const FramePrefix &frame,Iter check,Iter finish,Iter ret,Iter end,
                 std::unordered_set<U32> &out) {
    const auto compare=std::next(check),branch=std::next(compare),fail=std::next(ret);
    const auto &jump=branch->second;
    if (fail==end || std::next(fail)!=end || !plain(jump) || jump.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ ||
        jump.direct!=fail->first || jump.incoming || jump.guard || jump.loop_latch || jump.loop_head || jump.compare_back)
        return false;
    if (!linux_fail(image,fail)) return false;
    const auto store=std::next(frame.body);
    const auto &initial=frame.body->second;
    const auto &save=store->second;
    const auto &load=check->second;
    const auto &verify=compare->second;
    if (!two(initial,ZYDIS_MNEMONIC_MOV) || !canary_tls(initial.ops[1]) || !scratch_register(image,initial.ops[0]) ||
        !two(save,ZYDIS_MNEMONIC_MOV) || !local_slot(frame,save.ops[0]) || !reg(save.ops[1],initial.ops[0].reg.value) ||
        !two(load,ZYDIS_MNEMONIC_MOV) || !scratch_register(image,load.ops[0]) || load.ops[0].reg.value==ZYDIS_REGISTER_RAX ||
        load.ops[0].reg.value==ZYDIS_REGISTER_RDX || initial.incoming || save.incoming || load.incoming || verify.incoming)
        return false;
    const auto coord=frame.frame.address(save.ops[0]);
    const auto same_slot=[&](const ZydisDecodedOperand &v) {return local_slot(frame,v) && frame.frame.address(v)==coord;};
    if (!reg(verify.ops[0],load.ops[0].reg.value)) return false;
    const bool subtract=(two(verify,ZYDIS_MNEMONIC_SUB) || two(verify,ZYDIS_MNEMONIC_XOR)) &&
        same_slot(load.ops[1]) && canary_tls(verify.ops[1]);
    const bool compare_tls=two(verify,ZYDIS_MNEMONIC_CMP) && canary_tls(load.ops[1]) && same_slot(verify.ops[1]);
    if ((!subtract && !compare_tls) || !cookie_body(image,frame,std::next(store),check,coord,initial.ops[0].reg.value))
        return false;
    hide(out,frame.body,std::next(store));
    hide(out,check,finish);
    out.insert(fail->first);
    return true;
}

bool gs_check(const Image &image,Iter call,U32 cookie) {
    const auto &op=call->second;
    if (!plain(op) || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !op.direct) return false;
    const auto bytes=image.at(*op.direct,true);
    U32 ip=*op.direct;
    const auto limit=std::min<std::size_t>(bytes.size(),max_cookie_check_bytes);
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
    const auto decode=[&]() {
        const auto offset=ip-*op.direct;
        return offset<limit && ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,
            bytes.data()+offset,limit-offset,&ins,operands));
    };
    if (!decode() || ins.mnemonic!=ZYDIS_MNEMONIC_CMP || ins.operand_count_visible!=2 ||
        !reg(operands[0],ZYDIS_REGISTER_RCX) || operands[1].size!=64 ||
        xref::static_address(image,ip,ins,operands[1])!=cookie) return false;
    ip+=ins.length;
    if (!decode() || ins.mnemonic!=ZYDIS_MNEMONIC_JNZ || !ins.raw.imm[0].is_relative) return false;
    const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
    ip+=ins.length;
    if (!decode() || ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_count_visible || target<std::int64_t(ip)+ins.length ||
        target>=image.pe.image_size) return false;
    // Require an assigned failure helper on the taken edge.
    ip=static_cast<U32>(target);
    if (!decode() || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !ins.raw.imm[0].is_relative) return false;
    const auto failure=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
    if (failure<0 || failure>=image.pe.image_size) return false;
    const auto name=image.display_name(static_cast<U32>(failure));
    if (name!="__report_gsfailure" && name!="__report_securityfailure") return false;
    NoReturnCalls no_return(image);
    return no_return.stops(ip,static_cast<U32>(failure));
}

bool win_guard(const Image &image,const FramePrefix &frame,Iter check,Iter finish,std::unordered_set<U32> &out) {
    const auto mix=std::next(frame.body),store=std::next(mix),restore=std::next(check),call=std::prev(finish);
    const auto &initial=frame.body->second;
    const auto &save=store->second;
    const auto &load=check->second;
    if (!two(initial,ZYDIS_MNEMONIC_MOV) || !scratch_register(image,initial.ops[0]) || initial.ops[1].size!=64 ||
        initial.incoming || mix->second.incoming || save.incoming || load.incoming || restore->second.incoming || call->second.incoming)
        return false;
    const auto cookie=xref::static_address(image,frame.body->first,initial.ins,initial.ops[1]);
    if (!cookie || !image.loader_unchanged(*cookie,8)) return false;
    const auto temp=initial.ops[0].reg.value;
    const auto mix_with_sp=[](const Op &op,ZydisRegister v) {
        return two(op,ZYDIS_MNEMONIC_XOR) && reg(op.ops[0],v) && reg(op.ops[1],ZYDIS_REGISTER_RSP);
    };
    if (!mix_with_sp(mix->second,temp) || mix->second.live_flags_after || !two(save,ZYDIS_MNEMONIC_MOV) ||
        !local_slot(frame,save.ops[0]) || !reg(save.ops[1],temp) || !two(load,ZYDIS_MNEMONIC_MOV) ||
        !reg(load.ops[0],ZYDIS_REGISTER_RCX) || !local_slot(frame,load.ops[1]) ||
        frame.frame.address(save.ops[0])!=frame.frame.address(load.ops[1]) || !mix_with_sp(restore->second,ZYDIS_REGISTER_RCX) ||
        call->second.live_flags_after || !gs_check(image,call,*cookie) ||
        !cookie_body(image,frame,std::next(store),check,frame.frame.address(save.ops[0]),temp)) return false;
    hide(out,frame.body,std::next(store));
    hide(out,check,finish);
    return true;
}
}

std::unordered_set<U32> compiler_noise(const Image &image,const FunctionCode &code) {
    std::unordered_set<U32> hidden;
    if (code.ops.empty() || code.fragment || code.windowed || code.overlap) return hidden;
    auto first=code.ops.begin();
    const auto end=code.ops.end();
    if (first->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 && first->second.ins.length==4 && !first->second.incoming &&
        !first->second.non_branch_entry && !first->second.remote_label) {
        hidden.insert(first->first);
        if (!adjacent(first,std::next(first),end)) return hidden;
        ++first;
    }
    if (!code.partial.empty() || code.resume_rva || code.cfg_eh || code.inferred || !code.bound ||
        code.ops.size()>max_frame_instructions) return hidden;
    const auto frame=prefix(image,first,end);
    if (frame.body==first || frame.body==end) return hidden;
    const auto ret=std::find_if(frame.body,end,[](const auto &item) { return is_return(item.second); });
    if (ret==end || ret->second.incoming || !contiguous(first,ret,end)) return hidden;
    const auto restore=suffix(frame,ret,first,end);
    if (restore==end || restore->first<frame.body->first) return hidden;
    const bool cold=std::next(ret)!=end;
    if (std::distance(frame.body,restore)>=7) {
        const auto guard=std::prev(restore,3);
        if ((image.is_elf() && cold && linux_guard(image,frame,guard,restore,ret,end,hidden)) ||
            (!image.sysv_abi() && !cold && win_guard(image,frame,guard,restore,hidden))) {
            hide(hidden,first,frame.body);
            hide(hidden,restore,ret);
            return hidden;
        }
    }
    if (cold) return hidden;
    for (auto it=frame.body;it!=restore;++it) if (!stable_frame(image,it,frame)) return hidden;
    hide(hidden,first,frame.body);
    hide(hidden,restore,ret);
    return hidden;
}
}
