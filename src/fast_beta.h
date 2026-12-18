/* Binary64 two-corner filter. Failure always restarts from the raw observations. */
#include "gamma_math.h"
#ifdef CR_AVX2
#include "avx2_log.h"
#endif

typedef struct { double sum,second,L,M; } beta_stats;

static beta_stats beta_reduce(const float *data,size_t n) {
#ifdef CR_AVX2
    if(n>96) {
        size_t mid=(n/2)&~(size_t)15;
#else
    if(n>32) {
        size_t mid=n/2;
#endif
        beta_stats a=beta_reduce(data,mid),b=beta_reduce(data+mid,n-mid);
        return (beta_stats){a.sum+b.sum,a.second+b.second,a.L+b.L,a.M+b.M};
    }
    size_t i=0;
#ifdef CR_AVX2
    __m256d sum=_mm256_setzero_pd(),sq=sum,l=sum,m=sum;
    for(;i+4<=n;i+=4) {
        __m256d x=_mm256_cvtps_pd(_mm_loadu_ps(data+i));
        sum=_mm256_add_pd(sum,x);
        sq=_mm256_add_pd(sq,_mm256_mul_pd(x,x));
        l=_mm256_add_pd(l,four_logs(x));
        m=_mm256_add_pd(m,four_logs(_mm256_sub_pd(_mm256_set1_pd(1),x)));
    }
    beta_stats s={horizontal(sum),horizontal(sq),horizontal(l),horizontal(m)};
#else
    beta_stats s={0,0,0,0};
#endif
    for(;i<n;i++) {
        double x=data[i];
        s.sum+=x;
        s.second+=x*x;
        s.L+=ln_pos(x);
        s.M+=ln_pos(1-x);
    }
    return s;
}

#include "beta_candidate.h"

static int beta_fast(const float *data,size_t n,cr_beta_result *out) {
    beta_stats z=beta_reduce(data,n);
    double m=z.sum/n;
    uint32_t a,b;
    if(!beta_candidate(m,z.second/n-m*m,z.L/n,z.M/n,0,&a,&b)) return 0;
    *out=(cr_beta_result){(word){.k=a}.f,(word){.k=b}.f};
    return 1;
}
