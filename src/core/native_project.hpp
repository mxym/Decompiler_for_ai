#pragma once
#include "dfa/native_query.hpp"
#include "native_debug.hpp"
#include "native_pdb.hpp"
#include <map>
#include <memory>

namespace dfa::native {
struct Image;
struct FunctionCode;
struct FieldCall;
struct FlowListing;

// User declarations influence presentation only. The loader, function roots,
// xref index, boundary checks and no-return decisions use the original image.
class Project {
public:
    static std::unique_ptr<Project> read(const std::filesystem::path &path,const Image &image);
    static std::unique_ptr<Project> automatic(const Image &image,std::uint32_t entry,
                                               DebugTypes::ReturnHint *hint=nullptr,bool read_locals=true,
                                               DebugTypes::EntryEvidence *evidence=nullptr);
    std::string_view description() const {return observed_layout.empty() ? source : observed_layout;}
    bool from_pdb() const {return pdb_signature;}
    const DebugTypes::Locals &local_variables() const {return debug_locals;}
    const std::optional<std::string> &linkage() const {return debug_linkage;}
    std::optional<std::uint32_t> resolve(std::string_view name) const;
    std::string_view label(std::uint32_t rva) const;
    std::string_view comment(std::uint32_t rva) const;
    bool has_comments() const {return commented;}
    void append_comments(NativeLine &line,const FunctionCode &code,std::uint32_t anchor,
                         std::uint64_t first,std::uint64_t after) const;
    void annotate(NativeAnswer &answer,std::optional<std::uint32_t> subject) const;
    // Number of local observations preceding any conditional rows.
    std::size_t bind(const Image &image,std::uint32_t entry,FunctionCode &code,const FieldCall *via=nullptr) const;
    std::size_t query_fields(const Image &image,std::uint32_t entry,FunctionCode &code,const FlowListing *listing) const;
    void name_values(std::uint32_t entry,const FunctionCode &code,std::span<NativeLine> fields,std::string *leaf) const;
    bool typed(std::uint32_t entry) const;
    // Only for a verified mixed signature, before ABI slot projection.
    // Bit 0 denotes the exact spelling v1. No physical binding implied.
    std::optional<std::uint32_t> mixed_read_names() const {
        if (!mixed) return {};
        return read_names;
    }
    static void compact_unions(std::span<NativeLine> fields);
    struct Parameter { std::string_view name; unsigned bits; bool reference; };
    Parameter parameter(std::uint32_t entry,unsigned index) const {
        const auto *item=find(entry);
        const auto *p=item ? item->input(index) : nullptr;
        return p ? Parameter{p->name,p->bits,p->reference()} : Parameter{};
    }
    std::string_view parameter_record(std::uint32_t entry,unsigned index) const {
        const auto *item=find(entry);
        const auto *p=item ? item->input(index) : nullptr;
        return p ? p->record() : std::string_view{};
    }
    std::string_view floating_parameter(std::uint32_t entry,unsigned lane,unsigned bits) const {
        if (lane>=floating_inputs.size() || floating_inputs[lane].bits!=bits || !find(entry)) return {};
        return floating_inputs[lane].name;
    }
    std::string_view win64_stack_float(std::uint32_t entry,std::uint64_t offset,unsigned bits) const {
        const auto *item=find(entry);
        if (!item || offset<40 || offset%8 || offset/8>item->parameters.size()) return {};
        const auto &v=item->parameters[static_cast<std::size_t>(offset/8-1)];
        if ((bits==32 && v.type=="f32") || (bits==64 && v.type=="f64")) return v.name;
        return {};
    }
    unsigned return_width(std::uint32_t entry) const {
        const auto *item=find(entry);
        return item ? item->result.bits : 0;
    }
private:
    struct ConditionalFields;
    void bind_fields(const Image &image,std::uint32_t entry,FunctionCode &code,const FieldCall *via,
                     ConditionalFields *extra) const;
    struct Variable {
        std::string type, name;
        unsigned bits=0;
        std::uint32_t array_count=0;
        std::uint64_t union_id=0;
        unsigned address_length=0;
        std::uint32_t array_columns=0;
        std::string enumeration{};
        std::uint64_t bytes() const {
            return std::uint64_t(array_count ? array_count : 1u)*(bits/8);
        }
        std::string subscript(unsigned within) const {
            const auto index=within/(bits/8);
            if (!array_columns) return "["+std::to_string(index)+"]";
            return "["+std::to_string(index/array_columns)+"]["+std::to_string(index%array_columns)+"]";
        }
        bool reference() const {return type.ends_with('&');}
        bool storage() const {return !type.ends_with('*') && type.starts_with("bits");}
        bool floating() const {return type=="f32" || type=="f64";}
        std::string access(std::string text,unsigned read_bits,unsigned within) const {
            if (array_count) text+=subscript(within);
            // Even a complete integer read of an FP field observes its
            // representation. A numeric conversion would change the value.
            if (floating()) return "bits"+std::to_string(bits)+"("+text+")";
            if (!storage()) return text;
            if (read_bits==bits && !within) return type+"("+text+")";
            return "mem"+std::to_string(read_bits)+"[&"+text+
                   (within ? " + "+std::to_string(within) : "")+"]";
        }
        std::string_view record() const {
            return type.ends_with('*') || reference() ? std::string_view(type).substr(0,type.size()-1) : std::string_view{};
        }
    };
    struct Item {
        std::string label, declaration, comment;
        Variable result;
        std::vector<Variable> parameters;
        // Physical integer slot. A Win64 XMM argument leaves a hole at
        // its own position, unlike the independent SysV input sequences.
        const Variable *input(std::size_t slot) const {
            return slot<parameters.size() && !parameters[slot].floating() ? &parameters[slot] : nullptr;
        }
    };
    using Fields=std::map<std::uint32_t,Variable>;
    std::map<std::string,Fields,std::less<>> records;
    struct BitField { unsigned width; std::string name; bool signed_value; };
    // Ordered separately from byte-addressable fields. A machine word
    // can contain several declarations and unnamed padding at once.
    std::map<std::string,std::map<std::uint64_t,BitField>,std::less<>> bit_fields;
    std::map<std::string,std::map<std::uint32_t,std::string>,std::less<>> virtual_tables;
    std::map<std::string,std::uint32_t,std::less<>> record_sizes;
    std::map<std::string,std::uint32_t,std::less<>> names;
    std::map<std::uint32_t,Item> items;
    std::vector<DebugTypes::Alias> aliases;
    std::string source,observed_layout,bit_result;
    DebugTypes::Locals debug_locals;
    bool pdb_signature=false,commented=false,mixed=false;
    std::uint32_t read_names=0;
    std::optional<std::string> debug_linkage;
    struct FloatInput { std::string name; unsigned bits=0; };
    std::vector<FloatInput> floating_inputs;
    const Item *find(std::uint32_t rva) const;
    const Variable *member(std::string_view record,std::uint32_t offset,unsigned bits,unsigned &within) const;
    std::string bit_ranges(std::string_view record,std::uint32_t offset,unsigned bits) const;
    std::string_view vtable_owner(std::string_view record,std::int64_t offset) const;
    void parse(const Image &image,std::string_view line);
};
} // namespace dfa::native
