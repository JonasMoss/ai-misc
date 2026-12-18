#ifndef CR_BETA_FIT_H
#define CR_BETA_FIT_H
#include <stddef.h>
#if defined(_WIN32) && defined(CR_BUILD)
#define BETA_API __declspec(dllexport)
#else
#define BETA_API
#endif
enum { BETA_OK, BETA_INVALID, BETA_CONSTANT, BETA_UNRESOLVED };
typedef struct {float alpha,beta;} cr_beta_result;
/* Positive finite binary32 observations strictly below one.
   Only BETA_OK writes outputs. Both are then certified nearest. */
BETA_API int cr_beta_fit_f32(const float *x,size_t n,cr_beta_result *out);
enum { BETA_ALPHA_NEAREST=1, BETA_BETA_NEAREST=2 };
/* On success a clear bit indicates faithful rounding only. */
BETA_API int cr_beta_fit_round_f32(const float *x,size_t n,cr_beta_result *out,unsigned *nearest);
#endif
