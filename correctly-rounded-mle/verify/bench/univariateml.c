/* Bare-bones C translations of mlgamma_ and mlbeta_ from the R package
   univariateML 1.5.0 (CRAN), binary32 data in, binary32 estimates out.
   Kept literal: the same formulas, starting values and iteration limit,
   cancellation included. Two deliberate changes make the baseline stronger:
   the tolerance is sqrt(.Machine$double.eps) = 2^-26 instead of
   .Machine$double.eps^0.25 = 2^-13, and mlbeta_ returns the shapes at the
   final Newton iterate. The package breaks out of its loop before b <- b0
   and returns the previous iterate, off in about the fourth digit. Differences from R: sums accumulate in double, where R's sum and
   mean accumulate in long double and mean adds a correction pass; digamma and
   trigamma are the recurrence-plus-asymptotic versions below, not R's dpsifn.
   An R error (NaN in the Newton step or in a comparison) becomes
   CR_UNRESOLVED. Iteration limits only warn in R, so they return here too. */
#include "cr_common.h"
#include <float.h>
#include <math.h>

#define PI 3.14159265358979323846
#define RELTOL 0x1p-26
#define ITERLIM 100

/* digamma and trigamma to about double precision: reflect negative
   arguments, shift up to 12 with the recurrence, then the asymptotic series
   through x^-12 and x^-13. Poles give NaN and +Inf as in R. */
static double trigamma(double x);
static double digamma(double x) {
    if (isnan(x)) return x;
    if (x <= 0) {
        if (x == floor(x)) return NAN;
        return digamma(1 - x) - PI / tan(PI * x);
    }
    double r = 0;
    while (x < 12) { r += 1 / x; x += 1; }
    double u = 1 / x, v = u * u;
    return log(x) - r - .5 * u
         - v * (1. / 12 - v * (1. / 120 - v * (1. / 252 - v * (1. / 240 - v * (1. / 132 - v * 691 / 32760)))));
}
static double trigamma(double x) {
    if (isnan(x)) return x;
    if (x <= 0) {
        if (x == floor(x)) return INFINITY;
        double s = PI / sin(PI * x);
        return -trigamma(1 - x) + s * s;
    }
    double t = 0;
    while (x < 12) { t += 1 / (x * x); x += 1; }
    double u = 1 / x, v = u * u;
    return t + u + v * (.5 + u * (1. / 6 + v * (-1. / 30 + v * (1. / 42 + v * (-1. / 30 + v * (5. / 66 - v * 691 / 2730))))));
}

static float narrow(double x) {
    if (x > FLT_MAX) return x >= 0x1p128 - 0x1p103 ? INFINITY : FLT_MAX;
    return (float)x;
}
static int store(cr_result *out, double p, double q, double r, int three) {
    /* R returns whatever the iteration produced; only NaN is a failure. */
    if (isnan(p) || isnan(q) || isnan(r)) return CR_UNRESOLVED;
    union { float f; uint32_t u; } a = {narrow(p)}, b = {narrow(q)}, c = {narrow(r)};
    *out = (cr_result){.bits = {a.u, b.u, three ? c.u : 0}, .precision = 53};
    return CR_OK;
}

/* mlgamma_ with newton_raphson_1d. Scale is 1/rate, as a user would form it. */
CR_API int uml_gamma_fit(const void *data, size_t n, unsigned ib, unsigned ob, cr_result *out) {
    const float *x = data;
    if (ib != 32 || ob != 32 || !x || !n || !out) return CR_INVALID;
    double sum = 0, logs = 0;
    for (size_t i = 0; i < n; i++) {
        double u = x[i];
        if (!(u > 0 && u <= FLT_MAX)) return CR_INVALID;
        sum += u;
        logs += log(u);
    }
    double mean_hat = sum / n, lx_bar = logs / n, s = log(mean_hat) - lx_bar;
    double shape0 = 1 / (12 * s) * (3 - s + sqrt((s - 3) * (s - 3) + 24 * s)) * 0.9989 + 0.0102, shape = shape0;
    for (int i = 0; i < ITERLIM; i++) {
        shape = shape0 - (log(shape0) - digamma(shape0) - s) / (1 / shape0 - trigamma(shape0));
        if (isnan(shape)) return CR_UNRESOLVED;
        double rel = fabs((shape0 - shape) / shape0);
        if (isnan(rel)) return CR_UNRESOLVED;
        if (rel < RELTOL) break;
        shape0 = shape;
    }
    double rate = shape / mean_hat;
    return store(out, shape, rate, 1 / rate, 1);
}

/* mlbeta_: Newton in b = log(shape2), shape1 from three Newton steps that
   invert digamma. Returns the shape pair at the final iterate b0. */
CR_API int uml_beta_fit(const void *data, size_t n, unsigned ib, unsigned ob, cr_result *out) {
    const float *x = data;
    if (ib != 32 || ob != 32 || !x || !n || !out) return CR_INVALID;
    double ls = 0, lr = 0;
    for (size_t i = 0; i < n; i++) {
        double u = x[i];
        if (!(0 < u && u < 1)) return CR_INVALID;
        ls += log(u);
        lr += log(1 - u);
    }
    double s = ls / n, r = lr / n;
    double g1 = exp(s), g2 = exp(r);
    double b = log(0.5 + 0.5 * g2 / (1 - (g1 + g2)));
    double a = NAN, exp_b = NAN;
    for (int i = 0; i < ITERLIM; i++) {
        exp_b = exp(b);
        double digamma_b_r = digamma(exp_b) - r;
        double trigamma_b = trigamma(exp_b);
        double y = s + digamma_b_r;
        a = 1 / log(1 + exp(-y));
        a = a + (y - digamma(a)) / trigamma(a);
        a = a + (y - digamma(a)) / trigamma(a);
        a = a + (y - digamma(a)) / trigamma(a);
        double f = exp_b * (digamma_b_r - digamma(a + exp_b));
        double df = f + exp_b * exp_b * (trigamma_b - trigamma(a + exp_b) * (trigamma_b / trigamma(a) + 1));
        double b0 = b - f / df;
        double rel = fabs((b0 - b) / b0);
        if (isnan(rel)) return CR_UNRESOLVED;
        b = b0;
        if (rel < RELTOL) {
            exp_b = exp(b);
            double y = s + digamma(exp_b) - r;
            a = 1 / log(1 + exp(-y));
            a = a + (y - digamma(a)) / trigamma(a);
            a = a + (y - digamma(a)) / trigamma(a);
            a = a + (y - digamma(a)) / trigamma(a);
            break;
        }
    }
    return store(out, a, exp_b, 0, 0);
}

typedef int (*estimator)(const void *, size_t, unsigned, unsigned, cr_result *);
CR_API int repeat_fit(estimator f, const void *x, size_t n, cr_result *out, size_t times) {
    int rc = 0;
    for (size_t i = 0; i < times; i++) rc |= f(x, n, 32, 32, out);
    return rc;
}
