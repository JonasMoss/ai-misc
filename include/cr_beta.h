#ifndef CR_BETA_H
#define CR_BETA_H
#include "cr_common.h"

enum { CR_ALPHA = 1, CR_BETA = 2 };

/* Beta MLE from raw data. As cr_gamma_fit, but each observation must lie
   strictly between 0 and 1, and out->bits holds alpha and beta. */
CR_API int cr_beta_fit(const void *data, size_t n, unsigned input_bits,
                       unsigned output_bits, cr_result *out);
#endif
