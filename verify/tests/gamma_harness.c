/* Exercise the last pass of the Gamma search directly with a manufactured
   exact tie: no real sample has one (M9, conditional on Hypothesis G).
   Built with CR_REFERENCE. */
#include "../../src/gamma/gamma.c"

CR_API int test_last_pass(void) {
    /* Enclose d = G(q) at the shape midpoint q = 1 + 2^-24 above 1. */
    gamma_work z;
    search s = {.in = ieee(32), .out = ieee(32), .p = 4096, .index = 0, .w = &z};
    mpfr_init2(z.sum, 2162);
    mpfr_inits2(s.p, z.n, z.lo, z.hi, z.x, z.b, z.t, z.v, z.w, (mpfr_ptr)0);
    mpfr_set_d(z.x, 1 + 0x1p-24, R);
    mpfr_log(z.lo, z.x, D);
    mpfr_digamma(z.t, z.x, U);
    mpfr_sub(z.lo, z.lo, z.t, D);
    mpfr_log(z.hi, z.x, U);
    mpfr_digamma(z.t, z.x, D);
    mpfr_sub(z.hi, z.hi, z.t, U);
    cr_result t = {0};
    int good = sign(&s, 0x3f800000, 1) == 0 &&
               !locate(s.out, 0, sign, &s, 0, &t) &&     /* not last: ask for more */
               locate(s.out, 1, sign, &s, 0, &t) &&      /* last: faithful, even */
               t.bits[0] == 0x3f800000 && t.nearest == 0;
    mpfr_clears(z.sum, z.n, z.lo, z.hi, z.x, z.b, z.t, z.v, z.w, (mpfr_ptr)0);
    return good;
}
