#ifndef CR_GAMMA_FIT_H
#define CR_GAMMA_FIT_H
#include <stddef.h>
#if defined(_WIN32) && defined(CR_BUILD)
#define FIT_API __declspec(dllexport)
#else
#define FIT_API
#endif

enum { CR_SHAPE = 1, CR_RATE = 2, CR_SCALE = 4 };
enum { CR_OK = 0, CR_INVALID = 1, CR_CONSTANT = 2, CR_INTERNAL = 3 };
typedef struct {
    float shape, rate, scale;
    unsigned nearest; /* bit set iff nearest-even certified, else faithful */
} cr_gamma_result;

/* Exact positive finite IEEE binary32 observations, default MPFR exponent range.
   Results written only on CR_OK. See FIT.md for assumptions. */
FIT_API int cr_gamma_fit_f32(const float *x, size_t n, cr_gamma_result *out);
#endif
