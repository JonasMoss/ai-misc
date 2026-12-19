/* Conventional scalar Newton. Double working precision, binary32 I/O. */
#include "cr_common.h"
typedef struct { float alpha, beta; } cr_beta_result;
#define BETA_OK CR_OK
#define BETA_INVALID CR_INVALID
#define BETA_UNRESOLVED CR_UNRESOLVED
#define BETA_API static
#include <math.h>
#include <float.h>
static double digamma(double x,double *tri) {
    double r=0,t=0;
    while(x<12) {
        double q=1/x;
        r+=q;
        t+=q*q;
        x++;
    }
    double u=1/x,v=u*u;
    *tri=t+u+v*(.5+u*(1./6+v*(-1./30+v*(1./42+v*(-1./30+v*(5./66-v*691/2730))))));
    return log(x)-r-.5*u-v*(1./12-v*(1./120-v*(1./252-v*(1./240-v*(1./132-v*691/32760)))));
}
static float narrow(double x) {
    return x>FLT_MAX ? (x>=0x1p128-0x1p103 ? INFINITY : FLT_MAX) : (float)x;
}
BETA_API int nr_beta(const float *x,size_t n,cr_beta_result *out,unsigned *mask) {
    if(!x || n<2 || !out || !mask) return BETA_INVALID;
    double m=0,v=0,L=0,M=0;
    for(size_t i=0;i<n;i++) {
        double y=x[i];
        if(!(0<y && y<1)) return BETA_INVALID;
        m+=y; v+=y*y; L+=log(y); M+=log(1-y);
    }
    m/=n; v=v/n-m*m; L/=n; M/=n;
    if(!(v>0)) return BETA_UNRESOLVED;
    double k=m*(1-m)/v-1,a=m*k,b=(1-m)*k;
    if(a<.001) a=.001;
    if(b<.001) b=.001;
    for(int i=0;i<64;i++) {
        double A,B,C;
        double s=digamma(a+b,&C);
        double f=s-digamma(a,&A)+L,g=s-digamma(b,&B)+M;
        double det=A*B-C*(A+B);
        if(!(det>0)) break;
        double da=((B-C)*f+C*g)/det,db=((A-C)*g+C*f)/det;
        for(int j=0;j<64 && (a+da<=0 || b+db<=0);j++) { da*=.5; db*=.5; }
        a+=da; b+=db;
        if(!(a>0 && b>0)) break;
        if(fabs(da)<=1e-12*a && fabs(db)<=1e-12*b) {
            *out=(cr_beta_result){narrow(a),narrow(b)};
            *mask=0;
            return BETA_OK;
        }
    }
    return BETA_UNRESOLVED;
}
/* The library signature, binary32 to binary32 only. nearest stays 0. */
CR_API int nr_beta_fit(const void *x, size_t n, unsigned ib, unsigned ob, cr_result *out) {
    if (ib != 32 || ob != 32) return CR_INVALID;
    cr_beta_result r;
    unsigned mask;
    int rc = nr_beta(x, n, &r, &mask);
    if (rc) return rc;
    union { float f; uint32_t u; } a = {r.alpha}, b = {r.beta};
    *out = (cr_result){.bits = {a.u, b.u, 0}, .precision = 53};
    return CR_OK;
}
typedef int (*fit)(const void *, size_t, unsigned, unsigned, cr_result *);
CR_API int batch_beta(fit fn, const void *x, size_t n, cr_result *out, size_t reps) {
    int rc = 0;
    while (reps--) rc |= fn(x, n, 32, 32, out);
    return rc;
}
