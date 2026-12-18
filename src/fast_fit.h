/* Opportunistic binary64 certificate. Fall through on any uncertainty.
   FIT.md gives absolute error bounds for the statistics and score. */
#include "gamma_math.h"

typedef struct { double sum,logs; } partial;

static inline partial join(partial a,partial b) {
    return (partial){a.sum+b.sum,a.logs+b.logs};
}

#ifdef CR_AVX2
#include "avx2_fit.h"
#else
/* At most 32 additions per leaf, then at most 64 levels of reduction. */
static partial reduce(const float *data,size_t n) {
    if(n>32) {
        size_t h=n/2;
        return join(reduce(data,h),reduce(data+h,n-h));
    }
    partial a={0,0};
    for(size_t i=0;i<n;i++) {
        double x=data[i];
        a.sum+=x;
        a.logs+=ln_pos(x);
    }
    return a;
}

#endif

/* H(t)=t-log(1+t). Never subtract close logs on a tight cluster.
   Center on the computed mean. The missing H(exact_mean/m-1)
   is covered by the absolute term in the error budget. */
static double clustered(const float *data,size_t n,double m) {
    if(n>32) {
        size_t h=n/2;
        double a=clustered(data,h,m);
        if(a<0) return -1;
        double b=clustered(data+h,n-h,m);
        return b<0 ? -1 : a+b;
    }
    double sum=0;
    for(size_t i=0;i<n;i++) {
        double t=((double)data[i]-m)/m;
        if(t<-.125 || t>.125) return -1;
        double a=1./20;
        for(int k=19;k>=2;k--) a=1./k-t*a;
        sum+=t*t*a;
    }
    return sum;
}

static double midpoint(uint32_t k) {
    double a=(word){.u=k}.f;
    double b=k+1==INF_BITS ? 0x1p128 : (word){.u=k+1}.f;
    return (a+b)*.5;
}

static int fast_sign(unsigned kind, double b, double m, double d, double err) {
    double x=kind==CR_SHAPE ? b : (kind==CR_RATE ? b*m : m/b);
    /* Restrict to the range covered by the residual filter analysis. */
    if(!(x>=0x1p-60 && x<=0x1p200)) return 0;
    double r=residual(x,d);
    double e=err+0x1p-40*(d+1/x+(x<16));
    if(kind==CR_SCALE) r=-r;
    return r>e ? 1 : (r < -e ? -1 : 0);
}

static int fast_cell(unsigned kind,double guess,double m,double d,double err,float *out) {
    if(!(guess>0 && guess<=FLT_MAX)) return 0;
    word y={.f=(float)guess};
    if(!y.u || y.u>=INF_BITS) return 0;
    if(fast_sign(kind,midpoint(y.u-1),m,d,err)!=1 ||
       fast_sign(kind,midpoint(y.u),m,d,err)!=-1) return 0;
    *out=y.f;
    return 1;
}

static int fast_fit(const float *data,size_t n,cr_gamma_result *r) {
    partial z=reduce(data,n);
    double m=z.sum/(double)n,d=ln_pos(m)-z.logs/(double)n;
    double err=0x1p-37;
    if(d<0.01) {
        double h=clustered(data,n,m);
        if(h>=0) {
            d=h/(double)n;
            err=0x1p-90+0x1p-40*d;
        }
    }
    if(!(d>err && d<256)) return 0;
    double w=d*(1+1/(1+d));
    for(int i=0;i<5;i++) w=step(w,d);
    r->nearest=7;
    return fast_cell(CR_SHAPE,1/w,m,d,err,&r->shape) &&
           fast_cell(CR_RATE,(1/w)/m,m,d,err,&r->rate) &&
           fast_cell(CR_SCALE,w*m,m,d,err,&r->scale);
}
