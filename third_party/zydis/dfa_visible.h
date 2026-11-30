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
#ifdef __cplusplus
}
#endif
#endif
