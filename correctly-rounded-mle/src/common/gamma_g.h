#ifndef CR_GAMMA_G_H
#define CR_GAMMA_G_H
/* G(x) = log(x) - digamma(x) in binary64: a Newton step and the residual G(x) - d. */
#include "logpoly.h"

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

static inline double residual(double x, double d) {
    double y=x<16? x+16:x, z=1/y, t=z*z;
    double g=.5*z+t*(1./12-t*(1./120-t*(1./252-t*(1./240-t*(1./132-t*691/32760)))));
    if(x<16) {
        double s=0;
        for(int j=15;j>=0;--j) s+=1/(x+j);
        g+=s+(ln_pos(x)-ln_pos(y));
    }
    return g-d;
}
#endif
