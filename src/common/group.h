#ifndef CR_GROUP_H
#define CR_GROUP_H
/* Bounded grouping of equal observations for the MPFR passes, so a repeated
   value costs one directed logarithm. A slot counts equal words; a different
   word evicts the group, which is added with its count. Every observation is
   added exactly once whatever the collisions, so only speed depends on the
   data. 128 slots keep the frame under one page: these DLLs link no stack
   probe. Large binary16 samples are instead counted exactly, one counter per
   positive finite encoding (254 KB from the GMP allocator that MPFR uses). */
#include <gmp.h>
#include "ieee.h"
#define GROUP_SLOTS 128
typedef void (*group_add)(void *ctx, uint64_t word, uint64_t count);

static void for_groups(const unsigned char *p, size_t n, format in, group_add add, void *ctx) {
    if (in.bytes == 2 && n >= 2 * in.inf) {
        void *(*alloc)(size_t);
        void *(*resize)(void *, size_t, size_t);
        void (*release)(void *, size_t);
        mp_get_memory_functions(&alloc, &resize, &release);
        size_t size = (size_t)in.inf * sizeof(uint64_t);
        volatile uint64_t *count = alloc(size);   /* volatile: no memset call */
        for (uint64_t k = 0; k < in.inf; k++) count[k] = 0;
        for (size_t i = 0; i < n; i++) count[read_word(p, i, in)]++;   /* words checked by the caller */
        for (uint64_t k = 1; k < in.inf; k++)
            if (count[k]) add(ctx, k, count[k]);
        release((void *)count, size);
        return;
    }
    struct { uint64_t word, count; } slot[GROUP_SLOTS];
    for (unsigned i = 0; i < GROUP_SLOTS; i++) slot[i].count = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t k = read_word(p, i, in);
        unsigned h = (unsigned)((k * UINT64_C(0x9e3779b97f4a7c15)) >> 57);
        if (slot[h].count && slot[h].word != k) {
            add(ctx, slot[h].word, slot[h].count);
            slot[h].count = 0;
        }
        slot[h].word = k;
        slot[h].count++;
    }
    for (unsigned i = 0; i < GROUP_SLOTS; i++)
        if (slot[i].count) add(ctx, slot[i].word, slot[i].count);
}
#endif
