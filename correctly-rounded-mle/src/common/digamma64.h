#ifndef CR_DIGAMMA64_H
#define CR_DIGAMMA64_H
#include "logpoly.h"
/* Binary64 digamma with optional trigamma, for proposals and filters.
   BETA.md gives the error budget used where it decides acceptance. */
/* Shift to at least 16. */
static inline double psi(double x,double *tri) {
    double y=x<16?x+16:x, r=1/y,t=r*r;
    double g=.5*r+t*(1./12-t*(1./120-t*(1./252-t*(1./240-t*(1./132-t*691/32760)))));
    double slope=r+t*(.5+r*(1./6+t*(-1./30+t*(1./42-t/30))));
    double sum=0;
    if(x<16) for(int i=15;i>=0;--i) {
        double v=1/(x+i);
        sum+=v;
        slope+=v*v;
    }
    if(tri) *tri=slope;
    return (ln_pos(y)-g)-sum;
}

#endif
