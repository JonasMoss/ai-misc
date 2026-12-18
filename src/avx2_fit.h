#include "avx2_log.h"

static partial reduce(const float *data,size_t n) {
    if(n>96) {
        size_t h=(n/2)&~(size_t)15;
        return join(reduce(data,h),reduce(data+h,n-h));
    }
    __m256d sum=_mm256_setzero_pd(),logs=sum;
    size_t i=0;
    for(;i+4<=n;i+=4) {
        __m256d x=_mm256_cvtps_pd(_mm_loadu_ps(data+i));
        sum=_mm256_add_pd(sum,x);
        logs=_mm256_add_pd(logs,four_logs(x));
    }
    partial a={horizontal(sum),horizontal(logs)};
    for(;i<n;i++) {
        a.sum+=data[i];
        a.logs+=ln_pos(data[i]);
    }
    return a;
}
