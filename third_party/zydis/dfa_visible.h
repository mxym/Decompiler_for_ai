// Local extension to the bundled Zydis decoder. The cache belongs to one caller.
#ifndef DFA_ZYDIS_VISIBLE_H
#define DFA_ZYDIS_VISIBLE_H
#include "Zydis.h"
#ifdef __cplusplus
extern "C" {
#endif

#define ZYDIS_VISIBLE_SLOTS 1024
#define ZYDIS_VISIBLE_EXTENDED_SETS 256
typedef struct {
    ZydisDecodedInstruction instruction;
    ZydisDecodedOperand operands[3];
    ZyanU32 mode;
    ZyanU8 disp_operand, imm_operand;
} ZydisVisibleTemplate;
typedef struct {
    ZydisDecodedInstruction instruction;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    ZyanU8 bytes[16];
    ZyanU32 mode;
    ZyanU16 compare_mask;
    ZyanU8 disp_operand, disp_scale;
} ZydisExtendedTemplate;
typedef struct {
    // Zero the tag and validity arrays once. An entry is published only after a successful decode.
    ZyanU32 tags[ZYDIS_VISIBLE_SLOTS];
    ZyanU8 short_valid[ZYDIS_VISIBLE_EXTENDED_SETS], extended_state[ZYDIS_VISIBLE_EXTENDED_SETS];
    ZydisVisibleTemplate slots[ZYDIS_VISIBLE_SLOTS];
    ZydisExtendedTemplate short_forms[ZYDIS_VISIBLE_EXTENDED_SETS];
    ZydisExtendedTemplate extended[ZYDIS_VISIBLE_EXTENDED_SETS][2];
} ZydisVisibleCache;

ZyanStatus ZydisDecoderDecodeVisible(const ZydisDecoder* decoder, ZydisVisibleCache* cache,
    const void* buffer, ZyanUSize length, ZydisDecodedInstruction* instruction,
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]);
#if defined(_MSC_VER)
static
#endif
ZYAN_INLINE ZyanBool ZydisDfaVisibleData(const ZydisDecodedInstruction* ins) {
    if (ins->operand_count==ins->operand_count_visible) return ZYAN_TRUE;
    if (ins->encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return ZYAN_FALSE;
    switch (ins->meta.category) {
    case ZYDIS_CATEGORY_COND_BR:
        return (ins->opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins->opcode&0xf0)==0x70) ||
               (ins->opcode_map==ZYDIS_OPCODE_MAP_0F && (ins->opcode&0xf0)==0x80);
    case ZYDIS_CATEGORY_UNCOND_BR:
        return ins->mnemonic==ZYDIS_MNEMONIC_JMP && ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR;
    case ZYDIS_CATEGORY_CMOV: case ZYDIS_CATEGORY_SETCC:
        return ins->opcode_map==ZYDIS_OPCODE_MAP_0F;
    default: break;
    }
    switch (ins->mnemonic) {
    case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTC: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTS:
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_INC:
    case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_SBB:
    case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_COMISS: case ZYDIS_MNEMONIC_COMISD:
    case ZYDIS_MNEMONIC_UCOMISS: case ZYDIS_MNEMONIC_UCOMISD:
        return ZYAN_TRUE;
    case ZYDIS_MNEMONIC_IMUL: return ins->operand_count_visible>=2;
    /* The count (including CL or the implicit one) must be in the
       selected operands. Only FLAGS may be left out of these forms. */
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
    case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR:
    case ZYDIS_MNEMONIC_BSF: case ZYDIS_MNEMONIC_BSR: case ZYDIS_MNEMONIC_TZCNT:
    case ZYDIS_MNEMONIC_LZCNT: case ZYDIS_MNEMONIC_POPCNT:
        return ins->operand_count_visible==2;
    case ZYDIS_MNEMONIC_SHLD: case ZYDIS_MNEMONIC_SHRD:
        return ins->operand_count_visible==3;
    default: return ZYAN_FALSE;
    }
}

ZyanStatus ZydisDecoderDecodeSelected(const ZydisDecoder* decoder, ZydisVisibleCache* cache,
    const void* buffer, ZyanUSize length, ZydisDecodedInstruction* instruction,
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT]);
#ifdef __cplusplus
}
#endif
#endif
