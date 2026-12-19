#ifndef CR_GAMMA_H
#define CR_GAMMA_H
#include "cr_common.h"

enum { CR_SHAPE = 1, CR_RATE = 2, CR_SCALE = 4 };

/* Gamma MLE from raw data. data holds n packed little-endian IEEE words of
   input_bits (16, 32 or 64), each a positive finite observation taken as
   exact. On CR_OK, out->bits holds shape a, rate a/m and scale m/a in the
   output_bits format (16, 32 or 64), m the exact sample mean, each rounded
   separately. CR_INVALID: bad arguments or an observation that is not
   positive and finite. CR_CONSTANT: all observations equal, no finite MLE.
   CR_UNRESOLVED: defensive invariant failure. */
CR_API int cr_gamma_fit(const void *data, size_t n, unsigned input_bits,
                        unsigned output_bits, cr_result *out);
#endif
