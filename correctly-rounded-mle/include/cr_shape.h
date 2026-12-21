#ifndef CR_SHAPE_H
#define CR_SHAPE_H
#include "cr_common.h"

/* Supplied-statistic track. Given an exact positive finite gap d, return the
   Gamma shape a solving log(a) - digamma(a) = d, rounded to nearest, ties to
   even; +infinity on overflow. The gap is not computed from data here.
   Invalid inputs (zero, negative, infinite, NaN) give unspecified results.
   Assumes IEEE binary32 and binary64, round to nearest, no fast math. */
CR_API float cr_gamma_shape_f32(float d);

/* The same for binary16 encodings of d and of the result. */
CR_API uint16_t cr_gamma_shape_f16(uint16_t d);
#endif
