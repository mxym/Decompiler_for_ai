#pragma once
#include "native_debug.hpp"
#include <filesystem>
#include <string_view>

namespace dfa::native {
// Optional local CodeView metadata. A matching PDB only affects presentation.
class PdbTypes {
public:
    enum class Status { Missing, Incomplete, Loaded };
    Status status() const { return status_; }
    static std::string_view status_name(Status status);
    bool matches_public(const Image &image,std::uint32_t entry,std::string_view decorated,
                        std::string_view declared) const;
    // The contributing module omitted its symbol stream. A matching
    // function public and PE export identify only a name, never an ABI.
    std::string public_only(const Image &image,std::uint32_t entry) const;
    // A unique function public at this exact address. Display only.
    std::string public_label(const Image &image,std::uint32_t entry) const;
    PdbTypes(const Image &image,const std::filesystem::path &input);
    bool available() const {return state!=nullptr;}
    ~PdbTypes();
    void names(const Image &,debug::Names &) const;
    using Locals=DebugTypes::Locals;
    std::optional<DebugTypes::Function> lookup(const Image &image,std::uint32_t entry,
                                               DebugTypes::ReturnHint *hint=nullptr,Locals *locals=nullptr,
                                               DebugTypes::EntryEvidence *evidence=nullptr);
    std::vector<DebugTypes::RecordLayout> record_layouts(const Image &,std::uint32_t entry,DebugTypes::RecordFilter);
    static bool valid_name(std::string_view name);
    static DebugTypes::MemberOperator member_operator(std::string_view name);
    static std::string_view template_owner(std::string_view method);
    static constexpr std::uint64_t union_tag=std::uint64_t{1}<<63;
    std::string alternatives(std::uint32_t list,unsigned bytes,unsigned within,unsigned bits) const;

private:
    Status status_=Status::Missing;
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
