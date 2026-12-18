#include "../src/gamma.c"
typedef float (*shape_fn)(float);
CR_API void batch(shape_fn fn, uint32_t first, uint32_t n, uint32_t *out) {
    for(uint32_t i=0;i<n;i++)
        out[i]=(F32){.f=fn((F32){.u=first+i}.f)}.u;
}

/* Independent residual filter for exact binary32 midpoints.
   Conservative envelope. Recheck everything inside it with Arb. */
static double residual(double x, double d) {
    double y=x<16? x+16:x, z=1/y, t=z*z;
    double g=.5*z+t*(1./12-t*(1./120-t*(1./252-t*(1./240-t*(1./132-t*691/32760)))));
    if(x<16) {
        double s=0;
        for(int j=15;j>=0;--j) s+=1/(x+j);
        g+=s+(ln_pos(x)-ln_pos(y));
    }
    return g-d;
}
static int certain(uint32_t k, uint32_t b) {
    double d=(F32){.u=k}.f;
    if (!b || b>0x7f800000) return 0;
    if(b==0x7f800000) return d*(0x1p128-0x1p103)<.5;
    double x=(F32){.u=b}.f;
    double l=.5*(x+(F32){.u=b-1}.f);
    double h=.5*(x+(b==0x7f7fffff?0x1p128:(F32){.u=b+1}.f));
    if(d<=0x1p-51 || d>=0x1p58) {
        double target=d<1?.5:1.;
        return d*l<target && d*h>target;
    }
    if(l<0x1p-60 || h>0x1p52) return 0;
    double el=0x1p-42*(d+1/l+(l<16));
    double eh=0x1p-42*(d+1/h+(h<16));
    return residual(l,d)>el && residual(h,d)<-eh;
}
CR_API uint32_t filter(shape_fn fn, uint32_t first,uint32_t n,uint32_t *out) {
    uint32_t count=0;
    for(uint32_t i=0;i<n;i++) {
        uint32_t k=first+i;
        uint32_t b=(F32){.f=fn((F32){.u=k}.f)}.u;
        if(!certain(k,b)) {out[2*count]=k; out[2*count+1]=b; count++;}
    }
    return count;
}
