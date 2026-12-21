#ifndef CR_COMMON_H
#define CR_COMMON_H
#include <stddef.h>
#include <stdint.h>
#if defined(_WIN32) && defined(CR_BUILD)
#define CR_API __declspec(dllexport)
#else
#define CR_API
#endif

/* Status codes of cr_gamma_fit and cr_beta_fit. Only CR_OK writes the result. */
enum { CR_OK = 0, CR_INVALID = 1, CR_CONSTANT = 2, CR_UNRESOLVED = 3 };

/* bits[i] is the zero-extended IEEE encoding of estimate i in the requested
   output format. Bit i of nearest set: estimate i is certified round to
   nearest, ties to even. Clear: it is faithful, one of the two values that
   enclose the exact estimate, counting zero and +infinity. precision is the
   MPFR precision of the deciding pass, or 53 if the binary64 filter decided. */
typedef struct {
    uint64_t bits[3];
    unsigned nearest, precision;
} cr_result;
#endif
