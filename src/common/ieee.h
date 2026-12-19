#ifndef CR_IEEE_H
#define CR_IEEE_H
#include <stddef.h>
#include <stdint.h>
#include <float.h>
_Static_assert(sizeof(size_t) <= 8 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
               "requires IEEE binary32 and binary64 and at most 64-bit size_t");
typedef union { float f; uint32_t u; } F32;
typedef union { double d; uint64_t u; } F64;

/* An IEEE binary format. inf is the encoding of +infinity, one past the
   largest finite positive word. */
typedef struct { unsigned bits, bytes, frac, bias; uint64_t inf; } format;

static inline format ieee(unsigned bits) {
    switch (bits) {
    case 16: return (format){16, 2, 10, 15, 0x7c00};
    case 32: return (format){32, 4, 23, 127, 0x7f800000};
    case 64: return (format){64, 8, 52, 1023, UINT64_C(0x7ff0000000000000)};
    default: return (format){0};
    }
}

/* Packed little-endian words; any alignment. */
static inline uint64_t read_word(const unsigned char *p, size_t i, format f) {
    uint64_t k = 0;
    for (unsigned j = 0; j < f.bytes; j++) k |= (uint64_t)p[i * f.bytes + j] << (8 * j);
    return k;
}

/* Exact for every binary16, binary32 and binary64 word. */
static inline double word_double(uint64_t k, format f) {
    if (f.bytes == 8) return (F64){.u = k}.d;
    if (f.bytes == 4) return (F32){.u = (uint32_t)k}.f;
    unsigned e = (unsigned)(k >> 10) & 31, m = (unsigned)k & 1023;
    return e ? (F64){.u = ((uint64_t)(e - 15 + 1023) << 52) | ((uint64_t)m << 42)}.d
             : m * 0x1p-24;
}

/* Observation i as an exact double, for a width in bytes that is a constant
   at the call site: after inlining, the byte loop becomes one load and the
   format tests fold away. Hot loops are written once per width with it. */
#define CR_INLINE static inline __attribute__((always_inline))
CR_INLINE uint64_t word_at(const unsigned char *p, size_t i, unsigned bytes) {
    uint64_t k = 0;
    for (unsigned j = 0; j < bytes; j++) k |= (uint64_t)p[i * bytes + j] << (8 * j);
    return k;
}

CR_INLINE double value_at(const unsigned char *p, size_t i, unsigned bytes) {
    return word_double(word_at(p, i, bytes), ieee(8 * bytes));
}
#endif
