/* Conventional Gamma MLE, double working precision, float input/output.
   Newton on the shape profile with the population moment estimator as seed. */
#include "cr_common.h"
typedef struct { float shape, rate, scale; unsigned nearest; } cr_gamma_result;
#define CR_INTERNAL CR_UNRESOLVED
#include <float.h>
#include <math.h>

static double score(double a, double d, double *deriv) {
    /* Shift digamma and trigamma together. Expand their differences
       from log(y) and 1/y directly to avoid cancellation at large shape. */
    double y=a, s=0, ds=0;
    while(y<10) {
        double r=1/y;
        s+=r;
        ds-=r*r;
        y+=1;
    }
    if(y!=a) {
        s+=log(a/y);
        ds+=1/a-1/y;
    }
    double r=1/y, t=r*r;
    s+=r*.5+t*(1./12+t*(-1./120+t*(1./252+t*(-1./240+t*(1./132-t*691/32760)))));
    *deriv=ds-t*(.5+r*(1./6+t*(-1./30+t*(1./42+t*(-1./30+t*(5./66-t*691/2730))))));
    return s-d;
}

static float rounded(double x) {
    if(x>FLT_MAX) return x>=0x1p128-0x1p103 ? INFINITY : FLT_MAX;
    return (float)x;
}

static int fit(const float *x,size_t n,cr_gamma_result *out,int stable) {
    if(!x || !n || !out) return CR_INVALID;
    double sum=0, squares=0, logs=0;
    int different=0;
    for(size_t i=0;i<n;i++) {
        double u=x[i];
        if(!(u>0 && u<=FLT_MAX)) return CR_INVALID;
        different|=u!=x[0];
        sum+=u;
        squares+=u*u;
        logs+=log(u);
    }
    if(!different) return CR_CONSTANT;
    double m=sum/n, var=squares/n-m*m, d=log(m)-logs/n;
    /* Control: recompute tight samples about m, keeping Newton unchanged. */
    if(stable && (d<.01 || !(var>0))) {
        double vs=0,hs=0;
        for(size_t i=0;i<n;i++) {
            double dx=x[i]-m,t=dx/m;
            vs+=dx*dx;
            if(fabs(t)<.125) {
                double poly=1./20;
                for(int j=19;j>=2;j--) poly=1./j-t*poly;
                hs+=t*t*poly;
            } else hs+=t-log(x[i]/m);
        }
        var=vs/n;
        d=hs/n;
    }
    if(!(var>0 && d>0)) return CR_INTERNAL;
    double a=m*m/var;
    for(int i=0;i<64;i++) {
        double slope;
        double f=score(a,d,&slope);
        double delta=f/slope;
        double next=delta>=a ? a*.5 : a-delta;
        if(!(next>0 && next<=DBL_MAX)) return CR_INTERNAL;
        if(fabs(next-a)<=1e-12*next) {
            *out=(cr_gamma_result){rounded(next),rounded(next/m),rounded(m/next),0};
            return CR_OK;
        }
        a=next;
    }
    return CR_INTERNAL;
}

/* The library signature, binary32 to binary32 only. nearest stays 0:
   Newton gives no rounding guarantee. */
static int adapt(const void *data, size_t n, unsigned ib, unsigned ob, cr_result *out, int stable) {
    if (ib != 32 || ob != 32 || !n) return CR_INVALID;
    cr_gamma_result g;
    int rc = fit(data, n, &g, stable);
    if (rc) return rc;
    union { float f; uint32_t u; } a = {g.shape}, b = {g.rate}, c = {g.scale};
    *out = (cr_result){.bits = {a.u, b.u, c.u}, .precision = 53};
    return CR_OK;
}
CR_API int nr_gamma_fit(const void *x, size_t n, unsigned ib, unsigned ob, cr_result *out) {
    return adapt(x, n, ib, ob, out, 0);
}
CR_API int stable_gamma_fit(const void *x, size_t n, unsigned ib, unsigned ob, cr_result *out) {
    return adapt(x, n, ib, ob, out, 1);
}

/* One foreign-function call per batch for every algorithm. */
typedef int (*estimator)(const void *, size_t, unsigned, unsigned, cr_result *);
CR_API int repeat_fit(estimator f, const void *x, size_t n, cr_result *out, size_t times) {
    int rc = 0;
    for (size_t i = 0; i < times; i++) rc |= f(x, n, 32, 32, out);
    return rc;
}
