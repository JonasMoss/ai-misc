#ifndef CR_GROUP_H
#define CR_GROUP_H
/* Bounded grouping of equal observations for the MPFR passes, so a repeated
   value costs one directed logarithm. A slot counts equal words; a different
   word evicts the group, which is added with its count. Every observation is
   added exactly once whatever the collisions, so only speed depends on the
   data. 128 slots keep the frame under one page: these DLLs link no stack
   probe. */
#include "ieee.h"
#define GROUP_SLOTS 128
typedef void (*group_add)(void *ctx, uint64_t word, uint64_t count);

static void for_groups(const unsigned char *p, size_t n, format in, group_add add, void *ctx) {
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
