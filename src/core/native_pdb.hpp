#pragma once
#include "native_debug.hpp"
#include <filesystem>
#include <map>
#include <string_view>

namespace dfa::native {
// Optional local CodeView metadata. A matching PDB only affects presentation.
class PdbTypes {
public:
    bool matches_public(const Image &image,std::uint32_t entry,std::string_view decorated,
                        std::string_view declared) const;
    PdbTypes(const Image &image,const std::filesystem::path &input);
    bool available() const {return state!=nullptr;}
    ~PdbTypes();
    struct Locals {
        struct Field {
            std::string name;
            std::uint32_t offset,bytes,count;
        };
        struct Slot {
            std::string name;
            std::uint32_t begin,end,offset,bytes;
            std::vector<Field> fields;
        };
        struct Register {
            std::string_view reg;
            std::string name;
            std::uint32_t begin,end,type;
        };
        std::uint32_t frame=0,saved=0;
        std::vector<Slot> slots;
        std::vector<Register> registers;
        std::map<std::uint32_t,std::vector<Field>> pointees;
    };
    std::optional<DebugTypes::Function> lookup(const Image &image,std::uint32_t entry,
                                               DebugTypes::ReturnHint *hint=nullptr,Locals *locals=nullptr);
    static bool valid_name(std::string_view name);
    static constexpr std::uint64_t union_tag=std::uint64_t{1}<<63;
    std::string alternatives(std::uint32_t list,unsigned bytes,unsigned within,unsigned bits) const;

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
