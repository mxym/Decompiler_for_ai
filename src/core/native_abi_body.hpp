#pragma once
#include "native_exception.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"

namespace dfa::native {
// The graph borrows its listing. A checkout has sole access to the
// lazy MicroIR and returns it only after the last transfer finishes.
struct AbiBody final : FlowListing {
    struct Return {
        std::shared_ptr<Image::InputSummaries> cache;
        void operator()(AbiBody *) const noexcept;
    };
    using Ptr=std::unique_ptr<AbiBody,Return>;
    FlowRange range;
    std::optional<FunctionCFG> graph;

    bool ordinary(const Image &,bool check_indirect_exits=false,bool check_tables=false) const;
    static bool callback_cell(const Image &,FlowRange,std::uint32_t ip,
                              const ZydisDecodedInstruction &,const ZydisDecodedOperand &);

    AbiBody(const AbiBody &)=delete;
    AbiBody &operator=(const AbiBody &)=delete;
    static Ptr read(const Image &,FlowRange,unsigned credit,LocalBody,unsigned tables,
                    const ExceptionPaths *cleanups=nullptr);
    // A caller-bounded graph must never be published as a general summary.
    static Ptr scoped(FlowListing listing,FlowRange span) {
        return Ptr(new AbiBody(std::move(listing),span,nullptr));
    }
private:
    AbiBody(FlowListing listing,FlowRange span,const ExceptionPaths *cleanups);
};
} // namespace dfa::native
