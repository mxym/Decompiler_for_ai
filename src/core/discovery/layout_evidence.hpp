#pragma once
#include "../native_function.hpp"
#include "../native_exception.hpp"

namespace dfa::native::discovery {
// All costs are per request. Match the ordinary fields walk (4K ops)
// for each body. Bound fan-out even when many sites share a helper.
// Stop at the third transfer or a repeated owner, report an open edge.
struct LayoutLimits {
    static constexpr unsigned bodies=16,depth=3,sites=32;
    static constexpr unsigned observations=1024,work=bodies*4096;
    static constexpr unsigned links=4; // distinct dereferences, not byte offsets
};
struct LayoutEvidence {
    using U32=std::uint32_t;
    struct Link {
        std::int64_t offset;
        U32 site;
        unsigned invocation=0;
        auto operator<=>(const Link &) const=default;
    };
    struct Object {
        unsigned arg=0;
        std::vector<Link> loads;
        std::int64_t base=0;
    };
    struct Access {
        Object source;
        U32 site;
        unsigned bits,reads,writes;
        bool pointer,conflict;
        unsigned stride;
        bool scale_only;
    };
    struct Transfer {
        FieldCall call;
        Object loaded;
    };
    std::vector<Access> accesses;
    std::vector<Transfer> edges;
    unsigned cost=0;
    bool partial=false,limited=false,indirect=false;
    void transfer(const FieldCall &call,Object loaded);
    void finish(const FunctionCode &code);

    // A path number is local to a field walk. Rebase it onto the
    // original physical input. A load gets a separate witness even
    // when a different instruction reads exactly the same offset.
    static Object object(unsigned path,unsigned inputs,const auto &paths,const auto &fields) {
        Object result;
        while (path && path<paths.size()) {
            const auto &p=paths[path];
            if (p.entry_slot || p.result) return {};
            if (p.root && path<=inputs && p.addressable()) {
                result.arg=path;
                std::ranges::reverse(result.loads);
                return result;
            }
            if (p.parent>=fields.size() || result.loads.size()>=LayoutLimits::links) break;
            const auto &parent=fields[p.parent];
            if (parent.bits!=64 || parent.overlap || parent.storage || parent.read!=1 ||
                parent.write || parent.first_read==UINT32_MAX || !parent.choices.empty() || paths[parent.path].array_root) break;
            result.loads.push_back({parent.delta,parent.first_read});
            path=parent.path;
        }
        return {};
    }
    void capture(unsigned inputs,const auto &paths,const auto &fields) {
        accesses.clear();
        for (const auto &f:fields) {
            if (accesses.size()>=LayoutLimits::observations) {limited=true;break;}
            const auto &p=paths[f.path];
            auto src=object(p.array_root ? p.array_root : f.path,inputs,paths,fields);
            if (!src.arg || !f.choices.empty() || !f.bits || f.bits%8 || (!f.read && !f.write)) {
                partial=true;
                continue;
            }
            src.base=f.delta;
            accesses.push_back({std::move(src),f.ip,f.bits,f.read,f.write,f.pointer,
                                f.overlap || f.storage,p.stride,p.scale_only});
        }
    }
};
NativeAnswer layout_page(const Image &,FlowSession &,const NativeRequest &,ExceptionCache &);
} // namespace dfa::native::discovery
