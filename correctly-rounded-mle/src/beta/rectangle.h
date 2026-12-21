/* First step of every MPFR pass: propose by Newton's method, then certify
   both coordinates at once with the rectangle certificate (M4) on a box
   strictly inside both proposed output rounding cells, so a success means
   both estimates are nearest. Moments, Newton, the finite-difference
   trigamma and the box radii only propose; only the directed corner signs
   decide. */

#include "../common/cell.h"

/* Directed bounds for both scores at the exact point (a, b): lower bounds
   for dir D, upper for U. digamma increases, so the sum argument follows
   dir and the subtracted terms go the other way. */
static void corner_scores(beta_work *w, mpfr_rnd_t dir) {
    mpfr_rnd_t rev = dir == D ? U : D;
    mpfr_add(w->s, w->a, w->b, dir);
    mpfr_digamma(w->s, w->s, dir);
    mpfr_digamma(w->x, w->a, rev);
    mpfr_digamma(w->y, w->b, rev);
    mpfr_sub(w->f, w->s, w->x, dir);
    mpfr_sub(w->g, w->s, w->y, dir);
    mpfr_add(w->f, w->f, dir == D ? w->lo[0] : w->hi[0], dir);
    mpfr_add(w->g, w->g, dir == D ? w->lo[1] : w->hi[1], dir);
}

/* The box (l, m) +- 2^-j (1/A, 1/B) around the iterate. Near the MLE the
   scores at its corners are about (A-C) ra - C rb and (B-C) rb - C ra up to
   sign, and with ra/rb = B/A both are positive exactly when AB > C(A+B), the
   determinant of the information. Radii and iterate only propose: the box
   must lie strictly inside both proposed rounding cells, and only the
   directed signs at its actual corners decide. */
static int box(search *s, uint64_t ka, uint64_t kb, long j) {
    beta_work *w = s->w;
    mpfr_set_si_2exp(w->t, 1, -j, R);
    mpfr_div(w->da, w->t, w->A, R);
    mpfr_div(w->db, w->t, w->B, R);
    for (int side = 0; side < 2; side++) {
        mpfr_rnd_t dir = side ? U : D;
        if (side) {
            mpfr_add(w->a, w->l, w->da, U);
            mpfr_add(w->b, w->m, w->db, U);
        } else {
            mpfr_sub(w->a, w->l, w->da, D);
            mpfr_sub(w->b, w->m, w->db, D);
            if (mpfr_sgn(w->a) <= 0 || mpfr_sgn(w->b) <= 0) return 0;
        }
        /* Lower corner above both lower midpoints, upper below both upper. */
        int want = side ? -1 : 1;
        decode(w->t, ka - 1 + side, s->out, 1);
        if (want * mpfr_cmp(w->a, w->t) <= 0) return 0;
        decode(w->t, kb - 1 + side, s->out, 1);
        if (want * mpfr_cmp(w->b, w->t) <= 0) return 0;
        corner_scores(w, dir);
        if (want * mpfr_sgn(w->f) <= 0 || want * mpfr_sgn(w->g) <= 0) return 0;
    }
    return 1;
}

/* A proposed output encoding for v; 0 if out of range. */
static uint64_t proposed(mpfr_srcptr v, format o) {
    double d = mpfr_get_d(v, R);
    if (o.bytes == 8) return d > 0 && d <= DBL_MAX ? (F64){.d = d}.u : 0;
    estimate e;
    return rounding_cell(d, o.bytes == 2, &e) ? e.bits : 0;
}

/* Trigamma by a forward difference, for proposals only. */
static void trigamma(beta_work *w, mpfr_ptr v, mpfr_srcptr x, mpfr_prec_t p) {
    mpfr_div_2ui(w->t, x, (unsigned long)(p / 2), R);
    mpfr_add(w->h, x, w->t, R);
    mpfr_sub(w->t, w->h, x, R);
    mpfr_digamma(v, w->h, R);
    mpfr_digamma(w->k, x, R);
    mpfr_sub(v, v, w->k, R);
    mpfr_div(v, v, w->t, R);
}

static int rectangle(search *s, cr_result *r) {
    beta_work *w = s->w;
    /* Moment seed: concentration m(1-m)/v - 1. Iterate in (l, m). */
    mpfr_div(w->l, w->S1, w->N, R);
    mpfr_div(w->m, w->S2, w->N, R);
    mpfr_sqr(w->t, w->l, R);
    mpfr_sub(w->m, w->m, w->t, R);
    if (mpfr_sgn(w->m) <= 0) return 0;
    mpfr_ui_sub(w->t, 1, w->l, R);
    mpfr_mul(w->h, w->l, w->t, R);
    mpfr_div(w->h, w->h, w->m, R);
    mpfr_sub_ui(w->h, w->h, 1, R);
    mpfr_mul(w->m, w->t, w->h, R);
    mpfr_mul(w->l, w->l, w->h, R);
    if (mpfr_cmp_d(w->l, 0x1p-10) < 0) mpfr_set_d(w->l, 0x1p-10, R);
    if (mpfr_cmp_d(w->m, 0x1p-10) < 0) mpfr_set_d(w->m, 0x1p-10, R);
    int tries = 0;
    for (int it = 0; it < 64; it++) {
        /* Scores at the iterate, mean log bounds' lower ends. */
        mpfr_add(w->s, w->l, w->m, R);
        mpfr_digamma(w->f, w->s, R);
        mpfr_digamma(w->x, w->l, R);
        mpfr_digamma(w->y, w->m, R);
        mpfr_sub(w->g, w->f, w->y, R);
        mpfr_sub(w->f, w->f, w->x, R);
        mpfr_add(w->f, w->f, w->lo[0], R);
        mpfr_add(w->g, w->g, w->lo[1], R);
        trigamma(w, w->A, w->l, s->p);
        trigamma(w, w->B, w->m, s->p);
        trigamma(w, w->C, w->s, s->p);
        /* Newton step: the inverse information applied to the scores. */
        mpfr_add(w->t, w->A, w->B, R);
        mpfr_mul(w->t, w->t, w->C, R);
        mpfr_mul(w->det, w->A, w->B, R);
        mpfr_sub(w->det, w->det, w->t, R);
        if (mpfr_sgn(w->det) <= 0) return 0;
        mpfr_sub(w->t, w->B, w->C, R);
        mpfr_mul(w->da, w->t, w->f, R);
        mpfr_mul(w->t, w->C, w->g, R);
        mpfr_add(w->da, w->da, w->t, R);
        mpfr_div(w->da, w->da, w->det, R);
        mpfr_sub(w->t, w->A, w->C, R);
        mpfr_mul(w->db, w->t, w->g, R);
        mpfr_mul(w->t, w->C, w->f, R);
        mpfr_add(w->db, w->db, w->t, R);
        mpfr_div(w->db, w->db, w->det, R);
        for (int j = 0; j < 64; j++) {
            mpfr_add(w->h, w->l, w->da, R);
            mpfr_add(w->k, w->m, w->db, R);
            if (mpfr_sgn(w->h) > 0 && mpfr_sgn(w->k) > 0) break;
            mpfr_div_2ui(w->da, w->da, 1, R);
            mpfr_div_2ui(w->db, w->db, 1, R);
        }
        if (mpfr_sgn(w->h) <= 0 || mpfr_sgn(w->k) <= 0) return 0;
        /* Small relative step: try the certificate on the new iterate. */
        mpfr_div(w->t, w->da, w->h, R);
        int close = mpfr_zero_p(w->t) || mpfr_get_exp(w->t) <= -40;   /* |t| < 2^-40 */
        mpfr_div(w->t, w->db, w->k, R);
        close = close && (mpfr_zero_p(w->t) || mpfr_get_exp(w->t) <= -40);
        mpfr_set(w->l, w->h, R);
        mpfr_set(w->m, w->k, R);
        if (!close) continue;
        uint64_t ka = proposed(w->l, s->out), kb = proposed(w->m, s->out);
        /* Relative radii from just inside a binary16 cell down to well
           inside a binary64 cell, while the pass precision has room. */
        for (long j = 13; ka && kb && j + 24 < (long)s->p; j += 16)
            if (box(s, ka, kb, j)) {
                r->bits[0] = ka;
                r->bits[1] = kb;
                r->nearest = 3;
                return 1;
            }
        if (++tries == 4) return 0;
    }
    return 0;
}
