#pragma once
#include <cstdint>
#include <memory>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace dfa::native {
struct Image;
namespace debug {struct Names;}

class DebugTypes {
public:
    enum class EntryEvidence : std::uint8_t { Unavailable, Absent, Uncertain, Declared };
    // A result alone does not establish parameter count, hidden arguments
    // or their physical slots. It must never become a callable prototype.
    struct ReturnHint {
        enum class Kind : std::uint8_t { Unknown,Void,Signed,Unsigned,Boolean,Pointer,Reference,Float };
        enum class Source : std::uint8_t { Dwarf,Pdb,MsExport };
        Kind kind=Kind::Unknown;
        unsigned bits=0;
        Source source=Source::Dwarf;
        static ReturnHint msvc_export(const Image &image,std::uint32_t entry);
        bool known() const {return kind!=Kind::Unknown;}
        bool is_void() const {return kind==Kind::Void;}
        unsigned floating_bits() const {return kind==Kind::Float ? bits : 0;}
        unsigned gpr_bits() const {return kind==Kind::Float ? 0 : bits;}
        std::string description() const;
    };
    // Keep the integer storage spelling for ABI checks. The optional
    // enum name does not imply that a particular value is enumerated.
    struct Variable { std::string type,name,enumeration{}; };
    struct MemberOperator {
        unsigned inputs=0; // including this
        bool self_reference=false;
    };
    // A closed set of member spellings, separate from the identifier
    // rules for user declarations, debug types, parameters and fields.
    static MemberOperator member_operator(std::string_view name) {
        if (!name.starts_with("operator")) return {};
        name.remove_prefix(8);
        if (name=="!" || name==" bool") return {1,false};
        if (name=="==" || name=="!=" || name=="<" || name=="<=" || name==">" || name==">=")
            return {2,false};
        if (name=="++" || name=="--") return {1,true};
        if (name=="=") return {2,true};
        return {};
    }
    struct Member {
        std::string record;
        std::uint32_t offset;
        Variable field;
        std::uint32_t record_bytes=0;
        // Nonzero for a contiguous fixed array. The field's type then
        // describes one element, and offset addresses its first element.
        std::uint32_t array_count=0;
        // Opaque identity of the union itself, never an active member.
        std::uint64_t union_id=0;
        // Prefix of the field name identifying the outermost object
        // starting at this offset. Zero if no unique start is proven.
        unsigned address_length=0;
        // A proved row-major rank-2 member; array_count is still the total.
        std::uint32_t array_columns=0;
        // For a bit field, offset addresses the byte containing its
        // least significant bit. bit_offset is relative to this byte.
        unsigned bit_offset=0,bit_size=0;
    };
    enum class RecordLanguage : std::uint8_t { Cpp,Rust };
    enum class RecordBinding : std::uint8_t { Parameter,Local,Result };
    enum class RecordReference : std::uint8_t { Value,Pointer,Reference };
    enum class RecordSource : std::uint8_t { Dwarf,Pdb };
    struct RecordLayout {
        std::string name,variable;
        std::uint32_t bytes;
        RecordLanguage language;
        RecordBinding binding;
        RecordReference reference;
        RecordSource source;
        std::vector<Member> members;
    };
    struct RecordLayoutLimits {
        // Per selected declaration. The DWARF type reader separately charges
        // every index step and type expansion against its existing work bound.
        static constexpr unsigned objects=16,declarations=64,fields=64,name_bytes=512;
    };
    // The filter sees the leaf spelling before reading the record layout.
    // Results carry the full identity and never describe physical ABI inputs.
    using RecordFilter=bool (*)(RecordLanguage,std::string_view);
    std::vector<RecordLayout> record_layouts(const Image &,std::uint32_t entry,RecordFilter);
    // A local and a zero-based parameter occupy the same physical register
    // throughout [begin,end). Only a fully covered instruction can use it.
    struct Alias {
        std::string local,record;
        std::uint32_t argument,begin,end;
        std::string reg;
    };
    struct Function {
        std::uint32_t entry;
        Variable result;
        std::vector<Variable> parameters;
        std::vector<Member> members;
        struct VTable {
            std::string record,owner;
            std::uint32_t offset;
        };
        std::vector<VTable> vtables;
        std::vector<Alias> aliases;
        // A present but empty linkage name means that the declarations
        // cannot establish identity. Never fall back to the short name.
        std::optional<std::string> linkage;
        // Sole data-pointer member of a verified register-returned record.
        // The expression represents this payload, not a pointer to the record.
        std::string result_member;
        // Low and high lanes of a fully observed, packed Win64 result.
        // This spelling is for display only, never for a caller prototype.
        std::string packed_result;
        // Constructors and destructors describe parameters only. A void
        // placeholder is not a claim about the observed RAX result.
        bool constructor=false,destructor=false;
        // Caller-provided storage occupies a separate physical slot,
        // first on SysV and after this on Win64 instance methods.
        bool hidden_result=false;
        bool result_after_this=false;
        bool template_receiver=false;
    };
    // Optional locations are requested only for the function being read.
    // Register names reference static tables. Type keys are per function.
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
        // With CFA rows, slot offsets are distances below the caller's
        // stack pointer. Otherwise they are displacements above RSP.
        struct Cfa { std::uint32_t ip,bytes; };
        std::vector<Cfa> cfa;
        std::uint32_t frame=0,saved=0;
        // Current body only. Never infer a replacement ABI from locations.
        bool input_conflict=false;
        std::vector<Slot> slots;
        std::vector<Register> registers;
        std::map<std::uint32_t,std::vector<Field>> pointees;
    };
    static void names(const Image &,debug::Names &);
    explicit DebugTypes(const Image &image);
    bool available() const {return state!=nullptr;}
    ~DebugTypes();
    std::optional<Function> lookup(const Image &image,std::uint32_t entry,ReturnHint *hint=nullptr,
                                   Locals *locals=nullptr,bool register_inputs=false,EntryEvidence *evidence=nullptr);
    std::string alternatives(std::uint64_t id,unsigned within,unsigned bits) const;
    struct Choices {
        std::string names;
        bool add(std::string_view path) {
            if (path.empty() || names.find('|')!=names.npos || names==path ||
                names.size()+!names.empty()+path.size()>32) return false;
            if (!names.empty()) names+='|';
            names+=path;
            return true;
        }
    };

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
