#include "cr_mle.h"
#include <stdint.h>

typedef union { float f; uint32_t u; } F32;
typedef union { double d; uint64_t u; } F64;

/* Positive normal argument. Reduce to [0.75,1.5), then expand 2 atanh(z). */
static inline double ln_pos(double x) {
    F64 t = {.d=x};
    int k = (int)(t.u >> 52) - 1023;
    k += (int)((t.u >> 51) & 1);
    t.u -= (uint64_t)k << 52;
    double z=(t.d-1)/(t.d+1), w=z*z;
    double h=1./23;
    for(int j=21;j>=1;j-=2) h=1./j+w*h;
    return k*0x1.62e42fefa39efp-1 + 2*z*h;
}

/* Solve G(1/w)=d. This variable keeps the derivative near 1/2 to 1. */
static inline double step(double w, double d) {
    double x=1/w;
    if (x>=16) {
        double t=w*w;
        double g=w*.5+t*(1./12+t*(-1./120+t*(1./252+t*(-1./240+t/132))));
        double slope=.5+w*(1./6+t*(-1./30+t*(1./42-t/30)));
        return w+(d-g)/slope;
    }
    double y=x+12, r=1/y, t=r*r;
    double g=ln_pos(x/y)+r*.5+t*(1./12+t*(-1./120+t*(1./252+t*(-1./240+t*(1./132-t*691/32760)))));
    double slope=t*(.5+r*(1./6+t*(-1./30+t*(1./42-t/30))))-12*r*w;
    for(int j=11;j>=1;--j) {
        double v=1/(x+j);
        g+=v;
        slope+=v*v;
    }
    return w+((d-w)-g)/(1+slope*x*x);
}

static inline float candidate(float input) {
    double d=input;
    if (d<=0x1p-51) return (float)(.5/d);
    if (d>=0x1p58) return (float)(1/d);
    double w=d*(1+1/(1+d));
    for(int i=0;i<5;i++) w=step(w,d);
    return (float)(1/w);
}

CR_API float cr_gamma_shape_f32(float d) {
    /* Near-midpoint exceptions confirmed by Arb. */
    switch ((F32){.f=d}.u) {
    case 0x284100c1: return (F32){.u=0x5629c7a1}.f;
    case 0x33d29f17: return (F32){.u=0x4a9b93e5}.f;
    case 0x3cd96d04: return (F32){.u=0x419807bd}.f;
    case 0x3d6cf33f: return (F32){.u=0x410ce78e}.f;
    case 0x5a109909: return (F32){.u=0x24e29d63}.f;
    default: return candidate(d);
    }
}
