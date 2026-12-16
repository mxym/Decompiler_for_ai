// Reuse fully validated legacy integer forms across code locations. The key
// includes every prefix, opcode, ModRM and SIB byte. Only displacement and
// immediate bytes may differ. Extended encodings use the byte-checked templates below.
#include "dfa_visible.h"

ZYAN_STATIC_ASSERT(ZYDIS_VISIBLE_SLOTS == (1u << 10));
ZYAN_STATIC_ASSERT(ZYDIS_VISIBLE_EXTENDED_SETS == (1u << 8));

#if defined(ZYAN_X64)
#   include <emmintrin.h>
#   if defined(_MSC_VER)
#       include <intrin.h>
#   endif
#endif

// Constant operand counts let the C compiler inline common 1- and 2-operand copies.
static void ZydisCopyVisibleOperands(ZydisDecodedOperand* dst,
    const ZydisDecodedOperand* src, ZyanU8 count)
{
    switch (count)
    {
    case 0: break;
    case 1: *dst = *src; break;
    case 2: ZYAN_MEMCPY(dst, src, 2 * sizeof(*src)); break;
    case 3: ZYAN_MEMCPY(dst, src, 3 * sizeof(*src)); break;
    default: ZYAN_MEMCPY(dst, src, count * sizeof(*src)); break;
    }
}

// Only exact legacy templates with invariant operands may store hidden inputs.
// The upper bit leaves the existing cache layout and bucket capacity intact.
enum { ZYDIS_DFA_HAS_HIDDEN = 0x80 };

static void ZydisRestoreOperands(ZydisDecodedInstruction* ins, ZydisDecodedOperand* dst,
    const ZydisDecodedInstruction* saved, const ZydisDecodedOperand* src, ZyanBool all)
{
    *ins = *saved;
    const ZyanU8 count = all ? saved->operand_count : saved->operand_count_visible;
    ZydisCopyVisibleOperands(dst, src, count);
    if (all) ZYAN_MEMSET(&dst[count], 0, (ZYDIS_MAX_OPERAND_COUNT - count) * sizeof(*dst));
}

static ZyanU32 ZydisVisibleKey(const ZyanU8* p, ZyanUSize n)
{
    ZyanU32 pos = 0, rex = 0, op, mr = 0, sib = 0;
    if (!n) return 0;
    if ((p[0] & 0xF0) == 0x40)
    {
        rex = 1 + (p[0] & 15);
        if (++pos == n) return 0;
    }
    op = p[pos++];
    ZyanBool modrm;
    if (op < 0x40 && (op & 7) < 6)
        modrm = (op & 7) < 4;
    else if (((op & 0xF0) == 0x50) || ((op & 0xF0) == 0x70) || ((op & 0xF0) == 0xB0))
        modrm = ZYAN_FALSE;
    else if (op == 0x0F)
    {
        if (pos == n) return 0;
        op = 0x100 + p[pos++];
        if ((op & 0x1F0) == 0x180) modrm = ZYAN_FALSE;
        else if ((op & 0x1F0) == 0x140 || (op & 0x1F0) == 0x190 ||
                 op == 0x1AF || op == 0x1B6 || op == 0x1B7 || op == 0x1BE || op == 0x1BF)
            modrm = ZYAN_TRUE;
        else return 0;
    } else
    {
        switch (op)
        {
        case 0x68: case 0x6A: case 0x90: case 0xA8: case 0xA9:
        case 0xC3: case 0xE8: case 0xE9: case 0xEB:
            modrm = ZYAN_FALSE; break;
        case 0x63: case 0x69: case 0x6B: case 0x80: case 0x81: case 0x83:
        case 0x84: case 0x85: case 0x86: case 0x87: case 0x88: case 0x89:
        case 0x8A: case 0x8B: case 0x8D: case 0xC0: case 0xC1: case 0xC6: case 0xC7:
        case 0xD0: case 0xD1: case 0xD2: case 0xD3: case 0xF6: case 0xF7: case 0xFE: case 0xFF:
            modrm = ZYAN_TRUE; break;
        default: return 0;
        }
    }
    if (modrm)
    {
        if (pos == n) return 0;
        mr = p[pos++];
        if ((op == 0xC6 || op == 0xC7) && (mr & 0x38)) return 0;
        if (mr < 0xC0 && (mr & 7) == 4)
        {
            if (pos == n) return 0;
            sib = p[pos];
        }
    }
    return 1 + ((rex << 25) | (op << 16) | (mr << 8) | sib);
}

static ZyanU64 ZydisVisibleValue(const ZyanU8* p, ZyanU8 bits, ZyanBool sign)
{
    switch (bits)
    {
    case 8: return sign ? (ZyanU64)(ZyanI8)*p : *p;
    case 16: { ZyanU16 v; ZYAN_MEMCPY(&v, p, 2); return sign ? (ZyanU64)(ZyanI16)v : v; }
    case 32: { ZyanU32 v; ZYAN_MEMCPY(&v, p, 4); return sign ? (ZyanU64)(ZyanI32)v : v; }
    case 64: { ZyanU64 v; ZYAN_MEMCPY(&v, p, 8); return v; }
    default: ZYAN_UNREACHABLE;
    }
}

// Rich encodings include register selectors, mask/broadcast controls and, for
// 3DNow!, a trailing opcode. Match every byte except a proven memory
// displacement. Any suffix, including an immediate register selector, stays exact.
static ZyanU8 ZydisExtendedSlot(const ZyanU8* p, ZyanUSize n, ZyanU32 word)
{
    // Include the opcode and addressing shape beyond a long prefix. For EVEX
    // the first four bytes are *all* prefix; they cannot distinguish operations.
    unsigned mr_at = 0;
    if (p[0] == 0x62) mr_at = 5;
    else if (p[0] == 0xC4 || (p[0] == 0x8F && n > 1 && (p[1] & 31) >= 8)) mr_at = 4;
    else
    {
        unsigned op = (p[0] == 0x66 || p[0] == 0xF2 || p[0] == 0xF3 || p[0] == 0x67);
        if (op < n && (p[op] & 0xF0) == 0x40) ++op;
        if (op + 1 < n && p[op] == 0x0F)
            mr_at = op + ((p[op + 1] == 0x38 || p[op + 1] == 0x3A) ? 3u : 2u);
    }
    if (p[0] == 0xC4 && n >= 4 && (p[1] & 31) == 1 && p[3] == 0x77) mr_at = 0;
    if (mr_at && mr_at < n)
    {
        const ZyanU8 mr = p[mr_at];
        ZyanU32 shape = ((ZyanU32)p[mr_at - 1] << 8) | mr;
        const unsigned sib = (mr < 0xC0 && (mr & 7) == 4 && mr_at + 1 < n);
        if (sib) shape |= (ZyanU32)p[mr_at + 1] << 16;
        const unsigned shape_length = mr_at + 1 + sib;
        if (shape_length < 4) word &= (1u << (8 * shape_length)) - 1;
        word ^= shape * 0x85EBCA6Bu;
    }
    return (ZyanU8)(((word ^ (word >> 16)) * 2654435761u) >> 24);
}

static ZyanBool ZydisMatchInstruction(const ZyanU8* p, ZyanUSize n, const ZydisExtendedTemplate* t)
{
    if (n < t->instruction.length) return ZYAN_FALSE;
#if defined(ZYAN_X64)
    if (n >= 16)
    {
        const __m128i bytes = _mm_loadu_si128((const __m128i*)p);
        const __m128i saved = _mm_loadu_si128((const __m128i*)t->bytes);
        const unsigned equal = (unsigned)_mm_movemask_epi8(_mm_cmpeq_epi8(bytes, saved));
        return (equal & t->compare_mask) == t->compare_mask;
    }
#endif
    if (t->disp_operand == ZYDIS_MAX_OPERAND_COUNT_VISIBLE)
        return !ZYAN_MEMCMP(p, t->bytes, t->instruction.length);
    const unsigned offset = t->instruction.raw.disp.offset;
    const unsigned suffix = offset + t->instruction.raw.disp.size / 8;
    return !ZYAN_MEMCMP(p, t->bytes, offset) &&
           !ZYAN_MEMCMP(p + suffix, t->bytes + suffix, t->instruction.length - suffix);
}

#if defined(_MSC_VER)
#   define ZYDIS_SELECT_INLINE __forceinline
#elif defined(__GNUC__)
#   define ZYDIS_SELECT_INLINE __attribute__((always_inline)) inline
#else
#   define ZYDIS_SELECT_INLINE inline
#endif
static ZYDIS_SELECT_INLINE ZyanStatus ZydisDecoderDecodeSelectedInternal(const ZydisDecoder* decoder, ZydisVisibleCache* cache,
    const void* buffer, ZyanUSize length, ZydisDecodedInstruction* ins,
    ZydisDecodedOperand* operands, ZyanBool effects)
{
    if (!decoder || !ins || !buffer || !operands) return ZYAN_STATUS_INVALID_ARGUMENT;
    const ZyanU8* p = (const ZyanU8*)buffer;
    const ZyanBool reusable = cache && decoder->machine_mode == ZYDIS_MACHINE_MODE_LONG_64 &&
        decoder->stack_width == ZYDIS_STACK_WIDTH_64;
    const ZyanU32 key = reusable ? ZydisVisibleKey(p, length) : 0;
    const ZyanU32 slot = (key * 2654435761u) >> 22;
    ZydisVisibleTemplate* t = key ? &cache->slots[slot] : ZYAN_NULL;
    const ZyanBool same = key && cache->tags[slot] == key && t->mode == decoder->decoder_mode &&
        length >= t->instruction.length;
    const ZyanBool need_hidden = same && effects && !ZydisDfaVisibleData(&t->instruction);
    if (same && (!need_hidden || (t->disp_operand & ZYDIS_DFA_HAS_HIDDEN)))
    {
        ZydisRestoreOperands(ins, operands, &t->instruction, t->operands, need_hidden);
        if (effects && !need_hidden) ins->operand_count = ins->operand_count_visible;
        if (ins->raw.disp.size)
        {
            ins->raw.disp.value = (ZyanI64)ZydisVisibleValue(p + ins->raw.disp.offset, ins->raw.disp.size, ZYAN_TRUE);
            if (t->disp_operand < 3) operands[t->disp_operand].mem.disp.value = ins->raw.disp.value;
        }
        if (ins->raw.imm[0].size)
        {
            ins->raw.imm[0].value.u = ZydisVisibleValue(p + ins->raw.imm[0].offset,
                ins->raw.imm[0].size, ins->raw.imm[0].is_signed);
            operands[t->imm_operand].imm.value.u = ins->raw.imm[0].value.u;
        }
        return ZYAN_STATUS_SUCCESS;
    }
    ZydisExtendedTemplate* extended = ZYAN_NULL;
    ZyanU8 set = 0, way = 0;
    ZyanBool short_map = ZYAN_FALSE;
    if (!key && reusable && length)
    {
        ZyanU32 prefix = 0;
        if (length >= 4) ZYAN_MEMCPY(&prefix, p, 4);
        else for (ZyanUSize i = 0; i < length; ++i) prefix |= (ZyanU32)p[i] << (8 * i);

        // For two-byte VEX and legacy SSE the opcode is in the first four
        // bytes. Probe these compact encodings once. VEX3, EVEX and XOP use
        // the longer shape and a second way to distinguish their registers.
        short_map = p[0] == 0xC5 || p[0] == 0x0F ||
            (length >= 3 && (p[0] == 0x66 || p[0] == 0xF2 || p[0] == 0xF3) &&
             p[1] == 0x0F && p[2] != 0x38 && p[2] != 0x3A);
        ZyanBool hit;
        if (short_map)
        {
            // VZEROUPPER/VZEROALL end after the opcode. Ignore the following byte.
            if (p[0] == 0xC5 && length >= 3 && p[2] == 0x77) prefix &= 0xFFFFFF;
            set = (ZyanU8)(((prefix ^ (prefix >> 16)) * 2654435761u) >> 24);
            extended = &cache->short_forms[set];
            hit = cache->short_valid[set] && extended->mode == decoder->decoder_mode &&
                ZydisMatchInstruction(p, length, extended);
        } else
        {
            set = ZydisExtendedSlot(p, length, prefix);
            // Low bits mark valid ways; bit 2 identifies the most recently used.
            const ZyanU8 state = cache->extended_state[set];
            way = state >> 2;
            hit = ZYAN_FALSE;
            for (unsigned probe = 0; probe < 2; ++probe, way ^= 1)
            {
                extended = &cache->extended[set][way];
                if (!(state & (1u << way))) break;
                if (extended->mode != decoder->decoder_mode || !ZydisMatchInstruction(p, length, extended))
                    continue;
                if (probe) cache->extended_state[set] = (state & 3) | (way << 2);
                hit = ZYAN_TRUE;
                break;
            }
            if (!hit)
            {
                if ((state & 3) == 3) way = (state >> 2) ^ 1;
                extended = &cache->extended[set][way];
            }
        }
        if (hit && !(effects && !ZydisDfaVisibleData(&extended->instruction)))
        {
            ZydisRestoreOperands(ins, operands, &extended->instruction, extended->operands, ZYAN_FALSE);
            if (effects) ins->operand_count = ins->operand_count_visible;
            if (extended->disp_operand < ZYDIS_MAX_OPERAND_COUNT_VISIBLE)
            {
                const ZyanI64 disp = (ZyanI64)ZydisVisibleValue(p + ins->raw.disp.offset, ins->raw.disp.size, ZYAN_TRUE);
                ins->raw.disp.value = disp;
                operands[extended->disp_operand].mem.disp.value = disp * extended->disp_scale;
            }
            return ZYAN_STATUS_SUCCESS;
        }
    }
    ZydisDecoderContext context;
    ZYAN_CHECK(ZydisDecoderDecodeInstruction(decoder, &context, buffer, length, ins));
    const ZyanBool full = effects && !ZydisDfaVisibleData(ins);
    if (full && (decoder->decoder_mode & (1 << ZYDIS_DECODER_MODE_MINIMAL))) return ZYAN_STATUS_MISSING_DEPENDENCY;
    const ZyanU8 count = full ? ins->operand_count : ins->operand_count_visible;
    if (count) ZYAN_CHECK(ZydisDecoderDecodeOperands(decoder, &context, ins, operands, count));
    if (full) ZYAN_MEMSET(&operands[count], 0, (ZYDIS_MAX_OPERAND_COUNT - count) * sizeof(*operands));
    if (key && ins->operand_count_visible <= 3 && !ins->raw.imm[1].size)
    {
        ZyanU8 mem = 3, imm = 3;
        for (ZyanU8 i = 0; i < ins->operand_count_visible; ++i)
        {
            if (operands[i].type == ZYDIS_OPERAND_TYPE_MEMORY && operands[i].mem.disp.has_displacement) mem = i;
            if (operands[i].type == ZYDIS_OPERAND_TYPE_IMMEDIATE && operands[i].encoding) imm = i;
        }
        if (!ins->raw.imm[0].size || imm < 3)
        {
            t->mode = decoder->decoder_mode;
            t->instruction = *ins;
            const ZyanBool save_hidden = full && count <= 3 && !ins->raw.imm[0].size && !ins->raw.disp.size;
            t->disp_operand = mem | (save_hidden ? ZYDIS_DFA_HAS_HIDDEN : 0);
            t->imm_operand = imm;
            ZydisCopyVisibleOperands(t->operands, operands, save_hidden ? count : ins->operand_count_visible);
            cache->tags[slot] = key;
        }
    } else if (extended)
    {
        extended->mode = decoder->decoder_mode;
        extended->instruction = *ins;
        ZydisCopyVisibleOperands(extended->operands, operands, ins->operand_count_visible);
        if (length >= sizeof(extended->bytes))
            ZYAN_MEMCPY(extended->bytes, p, sizeof(extended->bytes));
        else
        {
            ZYAN_MEMSET(extended->bytes, 0, sizeof(extended->bytes));
            ZYAN_MEMCPY(extended->bytes, p, ins->length);
        }
        extended->compare_mask = (ZyanU16)((1u << ins->length) - 1);
        extended->disp_operand = ZYDIS_MAX_OPERAND_COUNT_VISIBLE;
        const ZyanU8 bits = ins->raw.disp.size;
        if (bits == 8 || bits == 16 || bits == 32)
        {
            for (ZyanU8 i = 0; i < ins->operand_count_visible; ++i)
            {
                if (operands[i].type != ZYDIS_OPERAND_TYPE_MEMORY || !operands[i].mem.disp.has_displacement)
                    continue;
                if (extended->disp_operand != ZYDIS_MAX_OPERAND_COUNT_VISIBLE)
                {
                    extended->disp_operand = ZYDIS_MAX_OPERAND_COUNT_VISIBLE;
                    break;
                }
                extended->disp_operand = i;
            }
            if (extended->disp_operand < ZYDIS_MAX_OPERAND_COUNT_VISIBLE)
            {
                const ZyanU16 displacement = (ZyanU16)(((1u << (bits / 8)) - 1) << ins->raw.disp.offset);
                extended->compare_mask &= (ZyanU16)~displacement;
                extended->disp_scale = 1;
#if !defined(ZYDIS_DISABLE_AVX512) || !defined(ZYDIS_DISABLE_KNC)
                if (bits == 8 && (ins->encoding == ZYDIS_INSTRUCTION_ENCODING_EVEX ||
                                 ins->encoding == ZYDIS_INSTRUCTION_ENCODING_MVEX))
                    extended->disp_scale = context.cd8_scale;
#endif
            }
        }
        if (short_map) cache->short_valid[set] = 1;
        else cache->extended_state[set] = (cache->extended_state[set] & 3) | (1u << way) | (way << 2);
    }
    if (effects && !full) ins->operand_count = ins->operand_count_visible;
    return ZYAN_STATUS_SUCCESS;
}

#undef ZYDIS_SELECT_INLINE
ZyanStatus ZydisDecoderDecodeVisible(const ZydisDecoder* decoder, ZydisVisibleCache* cache,
    const void* buffer, ZyanUSize length, ZydisDecodedInstruction* ins,
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT_VISIBLE])
{
    return ZydisDecoderDecodeSelectedInternal(decoder, cache, buffer, length, ins, operands, ZYAN_FALSE);
}

ZyanStatus ZydisDecoderDecodeSelected(const ZydisDecoder* decoder, ZydisVisibleCache* cache,
    const void* buffer, ZyanUSize length, ZydisDecodedInstruction* ins,
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT])
{
    return ZydisDecoderDecodeSelectedInternal(decoder, cache, buffer, length, ins, operands, ZYAN_TRUE);
}
