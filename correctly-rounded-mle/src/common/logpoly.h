#ifndef CR_LOGPOLY_H
#define CR_LOGPOLY_H
#include "ieee.h"
/* Positive normal binary64 argument. Reduce to [0.75,1.5), then expand
   2 atanh(z) through degree 23. GAMMA.md gives the error budget. */
static inline double ln_pos(double x) {
    F64 t = {.d = x};
    int k = (int)(t.u >> 52) - 1023;
    k += (int)((t.u >> 51) & 1);
    t.u -= (uint64_t)k << 52;
    double z = (t.d - 1) / (t.d + 1), w = z * z;
    double h = 1. / 23;
    for (int j = 21; j >= 1; j -= 2) h = 1. / j + w * h;
    return k * 0x1.62e42fefa39efp-1 + 2 * z * h;
}
#endif
