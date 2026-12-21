#ifndef CR_SEARCH_H
#define CR_SEARCH_H
/* Directed MPFR helpers and the rounding-cell search shared by both fits. */
#include <mpfr.h>
#include "cr_common.h"
#include "ieee.h"
#include "hooks.h"
#define R MPFR_RNDN
#define D MPFR_RNDD
#define U MPFR_RNDU

/* Exact value of positive word k, or with mid the midpoint above it. At the
   largest finite word the same formula gives the overflow threshold. Needs
   at most 54 significant bits, so it is exact at every precision used. */
static void decode(mpfr_ptr x, uint64_t k, format f, int mid) {
    uint64_t hidden = UINT64_C(1) << f.frac;
    int exp = (int)(k >> f.frac);
    uint64_t sig = (k & (hidden - 1)) + (exp ? hidden : 0);
    int power = (exp ? exp : 1) - (int)f.bias - (int)f.frac;
    if (mid) { sig = 2 * sig + 1; --power; }
    mpfr_set_uj(x, sig, R);
    mpfr_mul_2si(x, x, power, R);
}

/* Validate every word: positive (not zero, no sign bit) and below limit,
   the encoding of +infinity for Gamma and of 1 for Beta. CR_INVALID,
   CR_CONSTANT if all words are equal, else CR_OK. */
CR_INLINE int check_width(const unsigned char *p, size_t n, unsigned bytes, uint64_t limit) {
    uint64_t first = word_at(p, 0, bytes), different = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t k = word_at(p, i, bytes);
        if (!k || k >= limit) return CR_INVALID;
        different |= k ^ first;
    }
    return different ? CR_OK : CR_CONSTANT;
}

static int check_words(const unsigned char *p, size_t n, format in, uint64_t limit) {
    switch (in.bytes) {
    case 2: return check_width(p, n, 2, limit);
    case 4: return check_width(p, n, 4, limit);
    default: return check_width(p, n, 8, limit);
    }
}

/* sign(ctx, k, mid) is +1 if the exact estimate exceeds the value of word k
   (mid 0) or the midpoint above it (mid 1), -1 if it is below, and 0 if the
   enclosures cannot tell. Every nonzero answer must be backed by directed
   bounds. */
typedef int (*cell_sign)(void *ctx, uint64_t k, int mid);

/* Binary search over the encodings 0 .. f.inf for estimate index. Strict
   signs at both midpoints of a cell certify nearest rounding and set the
   nearest bit. An undecided midpoint returns 0, asking for more precision,
   except on the last pass: then strict signs at both neighbouring encodings
   certify that either is faithful, and the even one is returned. Zero and
   +infinity need no test because the estimate is positive and finite. */
static int locate(format f, int last, cell_sign sign, void *ctx, unsigned index, cr_result *r) {
    uint64_t l = 0, h = f.inf;
    while (l < h) {
        uint64_t j = l + (h - l) / 2;
        int s = sign(ctx, j, 1);
        if (s > 0) l = j + 1;
        else if (s < 0) h = j;
        else {
            if (!last || (j && sign(ctx, j, 0) != 1) ||
                (j + 1 < f.inf && sign(ctx, j + 1, 0) != -1)) return 0;
            r->bits[index] = j + (j & 1);
            return 1;
        }
    }
#ifdef CR_INJECT_TIES
    /* Discard the nearest decision and report what the last pass reports
       for a tie: the even one of the two encodings that strictly enclose
       the estimate. Kept nearest only if the estimate is exactly word l. */
    int at = !l ? 1 : l == f.inf ? -1 : sign(ctx, l, 0);
    if (at) {
        uint64_t j = at > 0 ? l : l - 1;
        r->bits[index] = j + (j & 1);
        return 1;
    }
#endif
    r->nearest |= 1u << index;
    r->bits[index] = l;
    return 1;
}
#endif
