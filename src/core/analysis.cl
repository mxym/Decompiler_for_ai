// The host pads each search tile by 15 bytes for vector loads. Only starts
// inside the owned interval can emit a hit; the halo supplies matches across tiles.
inline int word_byte_matches(uchar v, ushort expected) {
    return v == (uchar)expected || ((expected & 256) && v >= 'A' && v <= 'Z' && v + 32 == (uchar)expected);
}
inline int matches(__global const uchar *p, __global const ushort *word, uint len) {
    for (uint i = 0; i < len; ++i) {
        if (!word_byte_matches(p[i], word[i]))
            return 0;
    }
    return 1;
}
inline char16 byte_lanes(uchar16 v, ushort expected) {
    uchar c = (uchar)expected;
    uchar upper = (expected & 256) && c >= 'a' && c <= 'z' ? c - 32 : c;
    return (v == c) | (v == upper);
}
inline char16 anchor_lanes(__global const uchar *p, uint available, __global const ushort *word,
                           uint anchor, char16 candidates) {
    if (!anchor || !any(candidates))
        return candidates;
    if (anchor >= available)
        return (char16)0;
    return candidates & byte_lanes(vload16(0, p + anchor), word[anchor]);
}
__kernel void search_tile(__global const uchar *data, uint first, uint end, uint available,
                          __global const ushort *words, uint n0, uint n1, uint anchor0, uint anchor1,
                          __global uint *hits, uint capacity) {
    uint at = first + (uint)get_global_id(0) * 16;
    if (at >= end)
        return;
    uchar16 v = vload16(0, data + at);
    char16 a = byte_lanes(v, words[0]), b = n1 ? byte_lanes(v, words[n0]) : (char16)0;
    if (!any(a | b))
        return;
    a = anchor_lanes(data + at, available - at, words, anchor0, a);
    if (n1)
        b = anchor_lanes(data + at, available - at, words + n0, anchor1, b);
    if (!any(a | b))
        return;
    for (uint lane = 0; lane < min(16u, end - at); ++lane) {
        uint pos = at + lane;
        if (a[lane] && n0 <= available - pos && matches(data + pos, words, n0)) {
            if (atomic_add(hits, 0u) > capacity)
                return;
            uint id = atomic_inc(hits);
            if (id < capacity)
                hits[1 + id] = pos * 2;
        }
        if (b[lane] && n1 <= available - pos && matches(data + pos, words + n0, n1)) {
            if (atomic_add(hits, 0u) > capacity)
                return;
            uint id = atomic_inc(hits);
            if (id < capacity)
                hits[1 + id] = pos * 2 + 1;
        }
    }
}

inline uint folded_key(uchar c, uint fold) { return fold && c >= 'A' && c <= 'Z' ? c + 32u : c; }
inline void match_range(__global const uchar *data,uint pos,uint available,uint2 range,__global const uint *ids,
                        __global const uint4 *terms,__global const ushort *words,__global uint *out,uint capacity) {
    for (uint i=range.x;i<range.y;++i) {
        uint id = ids[i];
        uint4 term = terms[id];
        if (term.y <= available - pos && word_byte_matches(data[pos + term.z], words[term.x + term.z]) &&
            matches(data + pos, words + term.x, term.y)) {
            if (atomic_add(out, 0u) > capacity)
                return;
            uint j = atomic_inc(out);
            if (j < capacity) {
                out[1 + 2 * j] = pos;
                out[2 + 2 * j] = id;
            }
        }
    }
}

__kernel void search_many(__global const uchar *data,uint available,uint prefix,uint flags,
                          __global const uint *buckets,__global const uint4 *groups,__global const uint2 *ranges,
                          __global const uint *ids,__global const uint4 *terms,__global const ushort *words,
                          __global uint *out,uint capacity) {
    const uint pos=(uint)get_global_id(0), left=available-pos, fold=flags&1;
    if (flags&2)
        match_range(data,pos,available,ranges[folded_key(data[pos],fold)],ids,terms,words,out,capacity);
    if (left<prefix) return;
    const uint key=folded_key(data[pos+prefix-2],fold)*256+folded_key(data[pos+prefix-1],fold);
    const uint bucket=buckets[key];
    if (!bucket) return;
    const uint4 g=groups[bucket];
    uint2 r=g.xy;
    if (g.z!=0xffffffffu) {
        if (max(g.z,g.w)>=left) return;
        const uint a=folded_key(data[pos+g.z],fold);
        const uint hash=g.z==g.w ? a : (31*a+folded_key(data[pos+g.w],fold))&255;
        r=ranges[g.x+hash];
    }
    match_range(data,pos,available,r,ids,terms,words,out,capacity);
}

// Opcode tables come from the same CPU fast decoder. Zero means defer to Zydis.
// The host follows only reachable starts and checks the true remaining extent.
enum Form {
    Other,
    One,
    Ret,
    RegImmediate,
    ModRM,
    ModRM8,
    ModRM32,
    Move8,
    Move32,
    Lea,
    Call32,
    Jump32,
    Jump8,
    Condition8,
    Escape,
    Immediate8,
    Immediate32,
    Unary8,
    Unary32,
    Nop
};
inline uchar descriptor(__global const uchar *p, __global const uchar *forms) {
    uint rex = (p[0] & 240) == 64;
    uint h = rex + 1, imm = 0, kind = 0, len = 0;
    uint f = forms[p[rex]];
    if (f == Escape) {
        uchar op = p[h++];
        if ((op & 240) == 128)
            return (5 << 4) | (h + 4);
        f = forms[256 + op];
        if (f == Nop && (p[h] & 56))
            f = Other;
    }
    switch (f) {
    case One:
        len = h;
        break;
    case Ret:
        len = h;
        kind = 1;
        break;
    case RegImmediate:
        len = h + ((rex && (p[0] & 8)) ? 8 : 4);
        break;
    case Immediate8:
        len = h + 1;
        break;
    case Immediate32:
        len = h + 4;
        break;
    case Call32:
        len = h + 4;
        kind = 6;
        break;
    case Jump32:
        len = h + 4;
        kind = 3;
        break;
    case Jump8:
        len = h + 1;
        kind = 2;
        break;
    case Condition8:
        len = h + 1;
        kind = 4;
        break;
    case Move8:
    case Move32:
    case ModRM8:
    case ModRM32:
    case Unary8:
    case Unary32:
    case ModRM:
    case Lea:
    case Nop: {
        uint mr = p[h], mod = mr >> 6, rm = mr & 7, ext = mr & 56;
        if ((f == Lea && mod == 3) || ((f == Move8 || f == Move32) && ext) ||
            ((f == Unary8 || f == Unary32) && ext == 8))
            break;
        if (f == Move8 || f == ModRM8 || (f == Unary8 && !ext))
            imm = 1;
        if (f == Move32 || f == ModRM32 || (f == Unary32 && !ext))
            imm = 4;
        uint sib = mod != 3 && rm == 4;
        uint disp = mod == 1 ? 1 : (mod == 2 || (mod == 0 && (rm == 5 || (sib && (p[h + 1] & 7) == 5))) ? 4 : 0);
        len = h + 1 + sib + disp + imm;
        break;
    }
    }
    return (uchar)((kind << 4) | len);
}
__kernel void decode_lengths(__global const uchar *data, __global const uchar *forms, __global uchar *out, uint count) {
    uint at = (uint)get_global_id(0);
    if (at < count)
        out[at] = descriptor(data + at, forms);
}
// One independent traversal per requested entry. The scratch region belongs
// exclusively to this work item. Labels may be set before a target is visited.
typedef struct {
    uint offset, size, extent, inferred;
} FunctionRange;
__kernel void decode_pages(__global const uchar *data, __global const uchar *forms,
                           __global const FunctionRange *ranges, __global uchar *scratch, __global uint *stack,
                           __global uint *counts) {
    uint id = (uint)get_global_id(0);
    FunctionRange r = ranges[id];
    counts[id] = 0; // CPU handles unsupported instructions and any partial extent.
    if (!r.size)
        return;
    __global uchar *marks = scratch + r.offset;
    __global uint *pending = stack + r.offset;
    __global const uchar *base = data + r.offset;
    uint at = 0, sp = 0, seen = 0, check_calls = 0;
    for (;;) {
        if (at >= r.size || (marks[at] & 16))
            return;
        if (!(marks[at] & 15)) {
            uchar step = descriptor(base + at, forms);
            uint n = step & 15, kind = step >> 4;
            if (!n || n > r.size - at || seen == 4096)
                return;
            for (uint j = 1; j < n; ++j) {
                if (marks[at + j])
                    return;
                marks[at + j] = 16;
            }
            marks[at] |= n;
            if (kind == 6 && (r.inferred & 2)) {
                marks[at] |= 64;
                check_calls = 1u << 31;
            }
            ++seen;
            uint after = at + n;
            if (kind >= 2) {
                int disp;
                if (kind == 2 || kind == 4)
                    disp = as_char(base[after - 1]);
                else {
                    uint j = after - 4;
                    disp = as_int((uint)base[j] | ((uint)base[j + 1] << 8) | ((uint)base[j + 2] << 16) |
                                  ((uint)base[j + 3] << 24));
                }
                long target = (long)after + disp;
                // A transfer outside a bounded piece may reach a cold piece
                // owned by the same unwind chain. The host checks that metadata.
                if (!(r.inferred & 1) && kind != 6 && (target < 0 || target >= r.extent))
                    return;
                if (target >= 0 && target < r.extent && (kind == 6 || !(r.inferred & 1) || at || kind > 3 || !target)) {
                    if (target >= r.size || (marks[target] & 16))
                        return;
                    marks[target] |= 32;
                    if (kind != 6 && !((r.inferred & 1) && at == 0 && kind <= 3))
                        pending[sp++] = (uint)target;
                }
            }
            if (kind != 1 && kind != 2 && kind != 3) {
                at = after;
                continue;
            }
        }
        if (!sp)
            break;
        at = pending[--sp];
    }
    counts[id] = seen | check_calls;
}

// High fan-in at a single destination uses cooperative lanes. A broad wave
// usually has one or two predecessors per block and assigns one lane per block.
__kernel void reverse_frontier(__global const uint *offsets, __global const uint *parents, __global uint *distance,
                               __global const uint *front, __global uint *next, __global uint *count, uint level,
                               uint shift) {
    uint lane = (uint)get_global_id(0), v = front[lane >> shift], lanes = 1u << shift;
    for (uint i = offsets[v] + (lane & (lanes - 1)); i < offsets[v + 1]; i += lanes) {
        uint p = parents[i];
        if (atomic_cmpxchg(distance + p, 0xffffffffu, level) == 0xffffffffu)
            next[atomic_inc(count)] = p;
    }
}

// Advance a shrinking frontier through several levels in one work group.
// A growing wave is handed back in 'next' for parallel dispatch.
__kernel void reverse_tail(__global const uint *offsets, __global const uint *parents, __global uint *distance,
                           __global const uint *front, __global uint *next, __global uint *state, uint size,
                           uint level) {
    uint lane = get_local_id(0);
    __local uint current[128], produced;
    if (lane < size)
        current[lane] = front[lane];
    barrier(CLK_LOCAL_MEM_FENCE);
    for (uint step = 0; step < 64; ++step) {
        if (!lane)
            produced = 0;
        barrier(CLK_LOCAL_MEM_FENCE);
        ++level;
        if (lane < size) {
            uint v = current[lane];
            for (uint i = offsets[v]; i < offsets[v + 1]; ++i) {
                uint p = parents[i];
                if (atomic_cmpxchg(distance + p, 0xffffffffu, level) == 0xffffffffu)
                    next[atomic_inc(&produced)] = p;
            }
        }
        barrier(CLK_LOCAL_MEM_FENCE | CLK_GLOBAL_MEM_FENCE);
        size = produced;
        if (!size || size >= 128 || step == 63)
            break;
        if (lane < size)
            current[lane] = next[lane];
        barrier(CLK_LOCAL_MEM_FENCE | CLK_GLOBAL_MEM_FENCE);
    }
    if (!lane) {
        state[0] = size;
        state[1] = level;
    }
}

// Direct entries also explain this visit when another path can arrive later.
__kernel void guard_candidates(__global const uint4 *branches, __global const uint *distance, uint target,
                               __global uint *found, uint capacity) {
    uint4 b = branches[get_global_id(0)];
    if (b.x == target)
        return;
    uint td = b.y == 0xffffffffu ? 0xffffffffu : distance[b.y];
    uint fd = b.z == 0xffffffffu ? 0xffffffffu : distance[b.z];
    uint direct = td != fd && min(td, fd) == 0 && max(td, fd) != 0xffffffffu;
    if (!direct && (td == 0xffffffffu) == (fd == 0xffffffffu))
        return;
    uint i = atomic_inc(found);
    if (i < capacity) {
        found[1 + 2 * i] = min(td, fd);
        found[2 + 2 * i] = 4 * b.x + 2 * direct + (direct ? td == 0 : td != 0xffffffffu);
    }
}
