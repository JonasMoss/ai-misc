/* Binary64 filter for binary16 and binary32 data and outputs. Newton's
   method proposes the three estimates. Each is accepted only if strict signs
   at both midpoints of its rounding cell hold beyond the error budget in
   GAMMA.md. On any doubt the MPFR search starts again from the raw data. */
#include "../common/gamma_g.h"
#include "../common/cell.h"
#include "sign.h"
#ifdef CR_AVX2
#include "../common/avx2_log.h"
#endif

typedef struct { double sum, logs; } partial;

static inline partial join(partial a, partial b) {
    return (partial){a.sum + b.sum, a.logs + b.logs};
}

CR_INLINE partial leaf(const unsigned char *p, size_t n, unsigned bytes) {
    partial a = {0, 0};
    for (size_t i = 0; i < n; i++) {
        double x = value_at(p, i, bytes);
        a.sum += x;
        a.logs += ln_pos(x);
    }
    return a;
}

/* Pairwise reduction. Scalar leaves of at most 32 values; AVX2 leaves of at
   most 96 binary32 values, split at multiples of 16. */
static partial reduce(const unsigned char *p, size_t n, format in) {
#ifdef CR_AVX2
    if (in.bytes == 4) {
        if (n > 96) {
            size_t h = (n / 2) & ~(size_t)15;
            return join(reduce(p, h, in), reduce(p + 4 * h, n - h, in));
        }
        __m256d sum = _mm256_setzero_pd(), logs = sum;
        size_t i = 0;
        for (; i + 4 <= n; i += 4) {
            __m256d x = _mm256_cvtps_pd(_mm_loadu_ps((const float *)(p + 4 * i)));
            sum = _mm256_add_pd(sum, x);
            logs = _mm256_add_pd(logs, four_logs(x));
        }
        partial a = {horizontal(sum), horizontal(logs)};
        for (; i < n; i++) {
            double x = value_at(p, i, 4);
            a.sum += x;
            a.logs += ln_pos(x);
        }
        return a;
    }
#endif
    if (n > 32) {
        size_t h = n / 2;
        return join(reduce(p, h, in), reduce(p + h * in.bytes, n - h, in));
    }
    return in.bytes == 2 ? leaf(p, n, 2) : leaf(p, n, 4);
}

/* H(t) = t - log(1+t). Never subtract close logs on a tight cluster.
   Center on the computed mean. The missing H(exact_mean/m - 1) is covered
   by the absolute term in the error budget. */
CR_INLINE double cluster_leaf(const unsigned char *p, size_t n, unsigned bytes, double m) {
    double sum = 0;
    for (size_t i = 0; i < n; i++) {
        double t = (value_at(p, i, bytes) - m) / m;
        if (t < -.125 || t > .125) return -1;
        double a = 1. / 20;
        for (int k = 19; k >= 2; k--) a = 1. / k - t * a;
        sum += t * t * a;
    }
    return sum;
}

static double clustered(const unsigned char *p, size_t n, format in, double m) {
    if (n > 32) {
        size_t h = n / 2;
        double a = clustered(p, h, in, m);
        if (a < 0) return -1;
        double b = clustered(p + h * in.bytes, n - h, in, m);
        return b < 0 ? -1 : a + b;
    }
    return in.bytes == 2 ? cluster_leaf(p, n, 2, m) : cluster_leaf(p, n, 4, m);
}

static int fast_gamma(const unsigned char *p, size_t n, format in, format o, cr_result *out) {
    partial z = reduce(p, n, in);
    double m = z.sum / (double)n, d = ln_pos(m) - z.logs / (double)n;
    double err = 0x1p-37;
    if (d < 0.01) {
        double h = clustered(p, n, in, m);
        if (h >= 0) {
            d = h / (double)n;
            err = 0x1p-90 + 0x1p-40 * d;
        }
    }
    if (!(d > err && d < 256)) return 0;
    double w = d * (1 + 1 / (1 + d));
    for (int i = 0; i < 5; i++) w = step(w, d);
    double estimates[3] = {1 / w, (1 / w) / m, w * m};
    cr_result r = {.nearest = 7, .precision = 53};
    for (unsigned i = 0; i < 3; i++) {
        estimate cell;
        if (!rounding_cell(estimates[i], o.bytes == 2, &cell) ||
            fast_sign(1u << i, cell.lo, m, d, err) != 1 ||
            fast_sign(1u << i, cell.hi, m, d, err) != -1) return 0;
        r.bits[i] = cell.bits;
    }
    *out = r;
    return 1;
}
