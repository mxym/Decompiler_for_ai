#pragma once
#include "native_flow.hpp"

namespace dfa::native {
class ReferenceIndex;
struct ExceptionCache;
// Listing slots at a function entry must not turn an ordinary
// switch into a whole-function state machine.
std::optional<NativeAnswer> entry_table_page(FlowSession &,FlowRange,unsigned limit,unsigned skip);

// Enumerate image metadata directly. Metrics use the existing flow or
// reference session only when the selected view needs those facts.
class Catalog {
    using U32=std::uint32_t;
    enum Kind : unsigned char { Definition, Export, Forward, Slot, Lifecycle };
    struct Name {
        U32 at;
        Kind kind;
        std::string_view text;
        U32 ordinal=0;
    };
    const Image &image;
    bool have_names=false,have_slots=false,partial=false,incomplete_slots=false;
    std::vector<Name> names,imports,lifecycle;
    std::vector<U32> seeds;
    void read_exports();
    void read_names();
    void read_imports();
    NativeAnswer sites(FlowSession &flow,const NativeRequest &request);
    template<class Visit> void entries(U32 first,bool &incomplete,Visit &&visit);
public:
    explicit Catalog(const Image &source) : image(source) {}
    NativeAnswer page(std::optional<FlowSession> &flow,GpuMode gpu,const NativeRequest &request,
                      ReferenceIndex *index=nullptr,ExceptionCache *exceptions=nullptr,
                      const std::filesystem::path &xref_cache={});
};
} // namespace dfa::native
