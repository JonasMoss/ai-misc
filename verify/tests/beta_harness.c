/* Exercise the last pass of the Beta search directly, without waiting for
   a real sample to force a halfway ambiguity. Built with CR_REFERENCE. */
#include "../../src/beta/beta.c"

CR_API int test_last_pass(void) {
    /* A real sample on the last pass at 4096 bits: alpha is decided nearest. */
    const float sample[] = {.25f, .75f};
    search s = {.in = ieee(32), .out = ieee(32), .data = (const unsigned char *)sample, .n = 2, .p = 4096};
    cr_result r = {0};
    int good = attempt(&s, &r, 1) && (r.nearest & 1) &&
               r.bits[0] == (F32){.f = 1.9538947343826294f}.u;

    /* Manufacture an exact tie at the midpoint q = 1 + 2^-24 above alpha = 1.
       Equal mean logs make a = b the zero of K, so with
       L = M = psi(q) - psi(2q) the scores vanish at a = b = q. */
    beta_work w;
    s.w = &w;
    mpfr_inits2(s.p, BETA_VARIABLES);
    mpfr_set_d(w.x, 1 + 0x1p-24, R);
    mpfr_mul_2ui(w.y, w.x, 1, R);
    mpfr_digamma(w.f, w.x, D);
    mpfr_digamma(w.g, w.y, U);
    mpfr_sub(w.lo[0], w.f, w.g, D);
    mpfr_digamma(w.f, w.x, U);
    mpfr_digamma(w.g, w.y, D);
    mpfr_sub(w.hi[0], w.f, w.g, U);
    mpfr_set(w.lo[1], w.lo[0], R);
    mpfr_set(w.hi[1], w.hi[0], R);
    s.index = 0;
    cr_result t = {0};
    good = good && sign(&s, 0x3f800000, 1) == 0 &&
           !locate(s.out, 0, sign, &s, 0, &t) &&          /* not last: ask for more */
           locate(s.out, 1, sign, &s, 0, &t) &&           /* last: faithful, even */
           t.bits[0] == 0x3f800000 && t.nearest == 0;
    mpfr_clears(BETA_VARIABLES);
    return good;
}
