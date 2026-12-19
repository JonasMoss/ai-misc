#ifndef CR_AVX2_LOG_H
#define CR_AVX2_LOG_H
/* AVX2 build only. Binary64 lanes, no fast math or contraction. */
#include <immintrin.h>

static inline __m256d four_logs(__m256d x) {
    /* Same reduction as ln_pos. Add the high mantissa bit to the
       biased exponent to move the mantissa into [0.75,1.5). */
    __m256i bits=_mm256_castpd_si256(x);
    __m256i biased=_mm256_srli_epi64(_mm256_add_epi64(
        _mm256_srli_epi64(bits,51),_mm256_set1_epi64x(1)),1);
    __m256i scale=_mm256_sub_epi64(biased,_mm256_set1_epi64x(1023));
    __m256d m=_mm256_castsi256_pd(_mm256_sub_epi64(bits,_mm256_slli_epi64(scale,52)));
    /* Encode the small unsigned exponent as the low bits of 2^52. */
    __m256d k=_mm256_sub_pd(_mm256_castsi256_pd(_mm256_or_si256(
        biased,_mm256_set1_epi64x(0x4330000000000000LL))),_mm256_set1_pd(0x1p52+1023));
    __m256d one=_mm256_set1_pd(1);
    __m256d z=_mm256_div_pd(_mm256_sub_pd(m,one),_mm256_add_pd(m,one));
    __m256d w=_mm256_mul_pd(z,z);
    __m256d h=_mm256_set1_pd(1./23);
    for(int j=21;j>=1;j-=2)
        h=_mm256_add_pd(_mm256_set1_pd(1./j),_mm256_mul_pd(w,h));
    return _mm256_add_pd(_mm256_mul_pd(k,_mm256_set1_pd(0x1.62e42fefa39efp-1)),
                         _mm256_mul_pd(_mm256_add_pd(z,z),h));
}

static inline double horizontal(__m256d x) {
    __m128d a=_mm_add_pd(_mm256_castpd256_pd128(x),_mm256_extractf128_pd(x,1));
    return _mm_cvtsd_f64(_mm_add_sd(a,_mm_unpackhi_pd(a,a)));
}

#endif
