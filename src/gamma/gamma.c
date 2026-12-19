/* Gamma MLE from raw binary16, binary32 or binary64 data, rounded to
   binary16, binary32 or binary64. GAMMA.md gives the argument. */
#include "cr_gamma.h"
#include "../common/search.h"
#include "bound.h"
#include "../common/group.h"

typedef struct {
    format in, out;
    const unsigned char *data;
    size_t n;
    mpfr_prec_t p;
    unsigned index;
    gamma_work *w;
} search;

/* Estimate index 0, 1, 2 is shape, rate, scale. G decreases, so the scale
   residual has the opposite sign. */
static int sign(void *ctx, uint64_t k, int mid) {
    search *s = ctx;
    gamma_work *w = s->w;
    decode(w->b, k, s->out, mid);
    int dir = s->index == 2 ? -1 : 1;
    gamma_bound(w, 1u << s->index, D);
    if (mpfr_sgn(w->v) > 0) return dir;
    gamma_bound(w, 1u << s->index, U);
    return mpfr_sgn(w->v) < 0 ? -dir : 0;
}

#ifndef CR_REFERENCE
#include "fast.h"
#include "../common/digamma64.h"
#include "predict.h"
#endif

/* count copies of word k: the sum exactly (the product needs at most
   53 + 64 bits, below every pass precision), and outward bounds on the sum
   of logs, with the upper log one ulp above the lower when inexact. */
static void add_group(void *ctx, uint64_t k, uint64_t count) {
    search *s = ctx;
    gamma_work *z = s->w;
    decode(z->x, k, s->in, 0);
    mpfr_set_uj(z->v, count, R);
    mpfr_mul(z->w, z->v, z->x, R);
    mpfr_add(z->sum, z->sum, z->w, R);
    int inexact = mpfr_log(z->t, z->x, D);
    mpfr_mul(z->w, z->t, z->v, D);
    mpfr_add(z->lo, z->lo, z->w, D);
    if (inexact) mpfr_nextabove(z->t);
    mpfr_mul(z->w, z->t, z->v, U);
    mpfr_add(z->hi, z->hi, z->w, U);
}

/* One pass at precision s->p, from the raw data. */
static int attempt(search *s, cr_result *r, int last) {
    gamma_work z;
    s->w = &z;
    /* The largest positive binary64 sum in units of 2^-1074 fits 2162 bits. */
    mpfr_init2(z.sum, 2162);
    mpfr_inits2(s->p, z.n, z.lo, z.hi, z.x, z.b, z.t, z.v, z.w, (mpfr_ptr)0);
    mpfr_set_uj(z.n, s->n, R);
    mpfr_set_zero(z.sum, 1);
    mpfr_set_zero(z.lo, 1);
    mpfr_set_zero(z.hi, 1);
    /* The exact sum is the same however it is grouped, so 2162 bits stay enough. */
    for_groups(s->data, s->n, s->in, add_group, s);
    /* Bounds for d = log(mean) - mean(log x), stored in lo and hi. */
    mpfr_div(z.lo, z.lo, z.n, D);
    mpfr_div(z.hi, z.hi, z.n, U);
    mpfr_div(z.x, z.sum, z.n, D);
    mpfr_log(z.v, z.x, D);
    mpfr_sub(z.v, z.v, z.hi, D);
    mpfr_div(z.x, z.sum, z.n, U);
    mpfr_log(z.w, z.x, U);
    mpfr_sub(z.hi, z.w, z.lo, U);
    mpfr_set(z.lo, z.v, R);
    int ok = 1;
#ifndef CR_REFERENCE
    if (s->out.bytes == 8 && s->in.bytes <= 4 && s->p == 160 && predict_gamma(s, r)) ;
    else
#endif
    for (s->index = 0; s->index < 3 && ok; s->index++)
        ok = locate(s->out, last, sign, s, s->index, r);
    mpfr_clears(z.sum, z.n, z.lo, z.hi, z.x, z.b, z.t, z.v, z.w, (mpfr_ptr)0);
    s->w = NULL;
    return ok;
}

CR_API int cr_gamma_fit(const void *data, size_t n, unsigned input_bits,
                        unsigned output_bits, cr_result *out) {
    search s = {.in = ieee(input_bits), .out = ieee(output_bits), .data = data, .n = n};
    if (!data || !out || !n || !s.in.bytes || !s.out.bytes || n > SIZE_MAX / s.in.bytes)
        return CR_INVALID;
    uint64_t first = read_word(s.data, 0, s.in);
    int different = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t k = read_word(s.data, i, s.in);
        if (!k || k >= s.in.inf) return CR_INVALID;
        different |= k != first;
    }
    if (!different) return CR_CONSTANT;
#ifndef CR_REFERENCE
    if (s.in.bytes <= 4 && s.out.bytes <= 4 && fast_gamma(s.data, n, s.in, s.out, out))
        return CR_OK;
#endif
    static const mpfr_prec_t ladder[] = {160, 384, 1024, 2304, 4608, 8192};
    for (unsigned i = 0; i < 6; i++) {
        s.p = ladder[i];
        cr_result r = {.precision = (unsigned)ladder[i]};
        if (attempt(&s, &r, i == 5)) {
            *out = r;
            return CR_OK;
        }
    }
    return CR_UNRESOLVED;
}
