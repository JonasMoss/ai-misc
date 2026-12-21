/* Supplied-statistic track: the Gamma shape for an exact gap d. No MPFR.
   SHAPE.md gives the argument and the exhaustive checks behind each routine. */
#include "cr_shape.h"
#include "../common/gamma_g.h"

static inline double newton(double d) {
    double w = d * (1 + 1 / (1 + d));
    for (int i = 0; i < 5; i++) w = step(w, d);
    return w;  /* approximately 1/a */
}

static inline float candidate(float input) {
    double d = input;
    if (d <= 0x1p-51) return (float)(.5 / d);
    if (d >= 0x1p58) return (float)(1 / d);
    return (float)(1 / newton(d));
}

CR_API float cr_gamma_shape_f32(float d) {
    /* Near-midpoint exceptions confirmed by Arb. */
    switch ((F32){.f = d}.u) {
    case 0x284100c1: return (F32){.u = 0x5629c7a1}.f;
    case 0x33d29f17: return (F32){.u = 0x4a9b93e5}.f;
    case 0x3cd96d04: return (F32){.u = 0x419807bd}.f;
    case 0x3d6cf33f: return (F32){.u = 0x410ce78e}.f;
    case 0x5a109909: return (F32){.u = 0x24e29d63}.f;
    default: return candidate(d);
    }
}

/* Round positive finite x to the nearest binary16 encoding, ties to even.
   With quantum 2^q the result is N 2^q for an integer N, and its encoding
   is ((q + 24) << 10) + N, including subnormals, binade carries and
   overflow to +infinity (0x7c00). */
static uint16_t half_nearest(double x) {
    uint64_t u = (F64){.d = x}.u;
    int e = (int)(u >> 52) - 1023;                 /* x in [2^e, 2^(e+1)) */
    uint64_t m = (u & ((UINT64_C(1) << 52) - 1)) | (UINT64_C(1) << 52);
    int q = e - 10 < -24 ? -24 : e - 10;
    int s = q - (e - 52);                           /* at least 42 */
    if (s > 63) return 0;                           /* below 2^-25 */
    uint64_t n = m >> s, rest = m & ((UINT64_C(1) << s) - 1), half = UINT64_C(1) << (s - 1);
    if (rest > half || (rest == half && (n & 1))) n++;
    uint64_t bits = ((uint64_t)(q + 24) << 10) + n;
    return bits >= 0x7c00 ? 0x7c00 : (uint16_t)bits;
}

CR_API uint16_t cr_gamma_shape_f16(uint16_t d) {
    return half_nearest(1 / newton(word_double(d, ieee(16))));
}
