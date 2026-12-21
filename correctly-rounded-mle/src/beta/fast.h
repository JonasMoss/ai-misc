/* Binary64 two-corner filter for binary16 and binary32 data and outputs.
   On any doubt the MPFR search starts again from the raw data. */
#include "../common/logpoly.h"
#ifdef CR_AVX2
#include "../common/avx2_log.h"
#endif

typedef struct { double sum, second, L, M; } beta_stats;

CR_INLINE void beta_add(beta_stats *s, double x) {
    s->sum += x; s->second += x * x; s->L += ln_pos(x); s->M += ln_pos(1 - x);
}

CR_INLINE beta_stats beta_leaf(const unsigned char *p, size_t n, unsigned bytes) {
    beta_stats s = {0, 0, 0, 0};
    for (size_t i = 0; i < n; i++) beta_add(&s, value_at(p, i, bytes));
    return s;
}

static beta_stats beta_reduce(const unsigned char *p, size_t n, format in) {
#ifdef CR_AVX2
    if (in.bytes == 4) {
        if (n > 96) {
            size_t mid = (n / 2) & ~(size_t)15;
            beta_stats a = beta_reduce(p, mid, in), b = beta_reduce(p + 4 * mid, n - mid, in);
            return (beta_stats){a.sum + b.sum, a.second + b.second, a.L + b.L, a.M + b.M};
        }
        __m256d sum = _mm256_setzero_pd(), sq = sum, l = sum, m = sum;
        size_t i = 0;
        for (; i + 4 <= n; i += 4) {
            __m256d x = _mm256_cvtps_pd(_mm_loadu_ps((const float *)(p + 4 * i)));
            sum = _mm256_add_pd(sum, x);
            sq = _mm256_add_pd(sq, _mm256_mul_pd(x, x));
            l = _mm256_add_pd(l, four_logs(x));
            m = _mm256_add_pd(m, four_logs(_mm256_sub_pd(_mm256_set1_pd(1), x)));
        }
        beta_stats s = {horizontal(sum), horizontal(sq), horizontal(l), horizontal(m)};
        for (; i < n; i++) beta_add(&s, value_at(p, i, 4));
        return s;
    }
#endif
    if (n > 32) {
        size_t mid = n / 2;
        beta_stats a = beta_reduce(p, mid, in), b = beta_reduce(p + mid * in.bytes, n - mid, in);
        return (beta_stats){a.sum + b.sum, a.second + b.second, a.L + b.L, a.M + b.M};
    }
    return in.bytes == 2 ? beta_leaf(p, n, 2) : beta_leaf(p, n, 4);
}

#include "candidate.h"

static int fast_beta(const unsigned char *p, size_t n, format in, format o, cr_result *out) {
    beta_stats z = beta_reduce(p, n, in);
    double m = z.sum / n;
    uint32_t a, b;
    if (!beta_candidate(m, z.second / n - m * m, z.L / n, z.M / n, o.bytes == 2, &a, &b)) return 0;
    *out = (cr_result){.bits = {a, b, 0}, .nearest = 3, .precision = 53};
    return 1;
}
