#ifndef CR_MIXED_H
#define CR_MIXED_H
#include <stddef.h>
#include <stdint.h>
#if defined(_WIN32) && defined(CR_BUILD)
#define MIX_API __declspec(dllexport)
#else
#define MIX_API
#endif
enum { MIX_GAMMA=1, MIX_BETA=2 };
enum { MIX_OK=0, MIX_INVALID=1, MIX_CONSTANT=2, MIX_UNRESOLVED=3 };
typedef struct {
    uint64_t bits[3]; /* Gamma shape/rate/scale or Beta alpha/beta/unused */
    unsigned nearest, precision;
} cr_mixed_result;
/* Packed little-endian IEEE words. Widths in bits: 16, 32 or 64.
   Only MIX_OK writes out. Each set nearest bit certifies that coordinate. */
MIX_API int cr_fit_mixed(unsigned model,const void *data,size_t n,
                         unsigned input_bits,unsigned output_bits,cr_mixed_result *out);
#endif
