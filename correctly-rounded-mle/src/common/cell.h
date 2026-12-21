#ifndef CR_CELL_H
#define CR_CELL_H
#include "ieee.h"
typedef struct { uint32_t bits; double lo,hi; } estimate;

/* A guess may be wrong. Acceptance uses both exact boundaries in the
   requested format, never a narrowed certified estimate. */
/* Propose the binary16 (half) or binary32 encoding nearest x and the two
   midpoints that bound its rounding cell, exactly as binary64 values. */
static int rounding_cell(double x,int half,estimate *r) {
    if(half) {
        if(!(x>0 && x<65504.)) return 0;
        if(x<0x1p-14) {
            r->bits=(uint32_t)(x*0x1p24+.5);
        } else {
            uint64_t bits=(F64){.d=x}.u;
            r->bits=(uint32_t)(((bits-(UINT64_C(1008)<<52))+(UINT64_C(1)<<41))>>42);
        }
        if(!r->bits || r->bits>=0x7c00) return 0;
        unsigned e=r->bits>>10, frac=r->bits&1023;
        double step=(F64){.u=(uint64_t)(998+(e?e:1))<<52}.d;
        double y=step*(frac+(e?1024:0));
        r->lo=y-step*((e>1 && frac==0)?.25:.5);
        r->hi=y+step*.5;
    } else {
        if(!(x>0 && x<=FLT_MAX)) return 0;
        F32 v={.f=(float)x};
        if(!v.u) return 0;
        r->bits=v.u;
        double a=(F32){.u=v.u-1}.f;
        double b=v.u==0x7f7fffff ? 0x1p128:(F32){.u=v.u+1}.f;
        r->lo=(a+v.f)*.5;
        r->hi=(b+v.f)*.5;
    }
    return 1;
}
#endif
