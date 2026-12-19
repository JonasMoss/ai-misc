/* Beta MLE from raw binary16, binary32 or binary64 data, rounded to
   binary16, binary32 or binary64. BETA.md gives the argument. */
#include "cr_beta.h"
#include "../common/search.h"
#include "side.h"
#include "../common/group.h"

typedef struct {
    format in, out;
    const unsigned char *data;
    size_t n;
    mpfr_prec_t p;
    unsigned index;
    beta_work *w;
} search;

/* Estimate index 0 is alpha, 1 is beta: fix it at the tested value and
   equalize the two scores in the other shape (BETA.md, fallback sign test). */
static int sign(void *ctx, uint64_t k, int mid) {
    search *s = ctx;
    decode(s->w->a, k, s->out, mid);
    return beta_side_at(s->w, s->index, s->p, -1077, 2101);
}

#ifndef CR_REFERENCE
#include "fast.h"
#include "rectangle.h"
#endif

/* count copies of word k: outward bounds on the sums of log(x) and
   log(1-x). Never round 1-x to one before taking its log. */
static void add_group(void *ctx, uint64_t k, uint64_t count) {
    search *s = ctx;
    beta_work *w = s->w;
    decode(w->x, k, s->in, 0);
    mpfr_set_uj(w->z, count, R);
    /* Moments for the Newton seed only: rounded, never part of a decision. */
    mpfr_mul(w->t, w->x, w->z, R);
    mpfr_add(w->S1, w->S1, w->t, R);
    mpfr_mul(w->t, w->t, w->x, R);
    mpfr_add(w->S2, w->S2, w->t, R);
    for (int j = 0; j < 2; j++) {
        if (j) mpfr_neg(w->x, w->x, R);
        int inexact = j ? mpfr_log1p(w->y, w->x, D) : mpfr_log(w->y, w->x, D);
        mpfr_mul(w->t, w->y, w->z, D);
        mpfr_add(w->lo[j], w->lo[j], w->t, D);
        if (inexact) mpfr_nextabove(w->y);
        mpfr_mul(w->t, w->y, w->z, U);
        mpfr_add(w->hi[j], w->hi[j], w->t, U);
    }
}

/* One pass at precision s->p, from the raw data. */
static int attempt(search *s, cr_result *r, int last) {
    beta_work w;
    s->w = &w;
    mpfr_inits2(s->p, BETA_VARIABLES);
    mpfr_set_uj(w.N, s->n, R);
    for (int j = 0; j < 2; j++) {
        mpfr_set_zero(w.lo[j], 1);
        mpfr_set_zero(w.hi[j], 1);
    }
    mpfr_set_zero(w.S1, 1);
    mpfr_set_zero(w.S2, 1);
    for_groups(s->data, s->n, s->in, add_group, s);
    for (int j = 0; j < 2; j++) {
        mpfr_div(w.lo[j], w.lo[j], w.N, D);
        mpfr_div(w.hi[j], w.hi[j], w.N, U);
    }
    int ok = 1;
#ifndef CR_REFERENCE
    if (rectangle(s, r)) ;
    else
#endif
    for (s->index = 0; s->index < 2 && ok; s->index++)
        ok = locate(s->out, last, sign, s, s->index, r);
    mpfr_clears(BETA_VARIABLES);
    s->w = NULL;
    return ok;
}

CR_API int cr_beta_fit(const void *data, size_t n, unsigned input_bits,
                       unsigned output_bits, cr_result *out) {
    search s = {.in = ieee(input_bits), .out = ieee(output_bits), .data = data, .n = n};
    if (!data || !out || !n || !s.in.bytes || !s.out.bytes || n > SIZE_MAX / s.in.bytes)
        return CR_INVALID;
    uint64_t one = (uint64_t)s.in.bias << s.in.frac;   /* encoding of 1 */
    uint64_t first = read_word(s.data, 0, s.in);
    int different = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t k = read_word(s.data, i, s.in);
        if (!k || k >= one) return CR_INVALID;
        different |= k != first;
    }
    if (!different) return CR_CONSTANT;
#ifndef CR_REFERENCE
    if (s.in.bytes <= 4 && s.out.bytes <= 4 && fast_beta(s.data, n, s.in, s.out, out))
        return CR_OK;
#endif
    static const mpfr_prec_t ladder[] = {160, 384, 1024, 2304, 4608, 8192, 16384, 32768};
    for (unsigned i = 0; i < 8; i++) {
        s.p = ladder[i];
        cr_result r = {.precision = (unsigned)ladder[i]};
        if (attempt(&s, &r, i == 7)) {
            *out = r;
            return CR_OK;
        }
    }
    return CR_UNRESOLVED;
}
