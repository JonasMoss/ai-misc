#include "cr_gamma_fit.h"
#include <stdint.h>
#include <float.h>
#include <mpfr.h>

_Static_assert(sizeof(size_t)<=8 && sizeof(float)==4 && FLT_RADIX==2 &&
               FLT_MANT_DIG==24 && FLT_MAX_EXP==128 && DBL_MANT_DIG>=53,
               "requires IEEE binary32 and binary64");
typedef union { float f; uint32_t u; } word;
enum { INF_BITS=0x7f800000 };
#define DOWN MPFR_RNDD
#define UP MPFR_RNDU
#define NEAR MPFR_RNDN

#if !defined(CR_TEST_FALLBACK) && !defined(CR_MPFR_ONLY)
#include "fast_fit.h"
#endif

typedef struct {
    mpfr_t sum,n,lo,hi,b,x,t,v,w;
} work;

/* An outward bound for G(q)-d. q is b, b*sum/n, or sum/(b*n).
   G decreases, so use the opposite direction for q. */
static void bound(work *s, unsigned kind, mpfr_rnd_t dir) {
    mpfr_rnd_t rev=dir==UP ? DOWN : UP;
    if(kind==CR_SHAPE) mpfr_set(s->x,s->b,NEAR);
    else if(kind==CR_RATE) {
        mpfr_mul(s->x,s->b,s->sum,rev);
        mpfr_div(s->x,s->x,s->n,rev);
    } else {
        mpfr_mul(s->t,s->b,s->n,dir);
        mpfr_div(s->x,s->sum,s->t,rev);
    }
    mpfr_log(s->v,s->x,dir);
    mpfr_digamma(s->w,s->x,rev);
    mpfr_sub(s->v,s->v,s->w,dir);
    mpfr_sub(s->v,s->v,dir==UP?s->lo:s->hi,dir);
}

/* +1 means the fitted parameter exceeds b. Zero means unresolved. */
static int compare(work *s, unsigned kind, double b) {
    mpfr_set_d(s->b,b,NEAR);
    int sign=kind==CR_SCALE ? -1 : 1;
    bound(s,kind,DOWN);
    if(mpfr_cmp_ui(s->v,0)>0) return sign;
    bound(s,kind,UP);
    if(mpfr_cmp_ui(s->v,0)<0) return -sign;
    return 0;
}

static int locate(work *s, unsigned kind, float *out, unsigned *nearest, int last) {
    uint32_t l=0,h=INF_BITS;
    while(l<h) {
        uint32_t j=l+(h-l)/2;
        double a=(word){.u=j}.f;
        double b=j+1==INF_BITS ? 0x1p128 : (word){.u=j+1}.f;
        int c=compare(s,kind,(a+b)*0.5);
#ifdef CR_TEST_FALLBACK
        if((!j || compare(s,kind,a)>0) &&
           (j+1==INF_BITS || compare(s,kind,b)<0)) c=0;
#endif
        if(c>0) l=j+1;
        else if(c<0) h=j;
        else {
            if(!last) return 0;
            if((j && compare(s,kind,a)!=1) ||
               (j+1!=INF_BITS && compare(s,kind,b)!=-1)) return 0;
            *out=(word){.u=j+(j&1)}.f;
            return 1;
        }
    }
    *out=(word){.u=l}.f;
    *nearest|=kind;
    return 1;
}

static void accumulate(work *z,uint32_t key,size_t count) {
    mpfr_set_d(z->x,(word){.u=key}.f,NEAR);
    mpfr_set_uj(z->v,count,NEAR);
    mpfr_mul(z->w,z->v,z->x,NEAR); /* exact: at most 88 bits */
    mpfr_add(z->sum,z->sum,z->w,NEAR);
    int inexact=mpfr_log(z->t,z->x,DOWN);
    mpfr_mul(z->w,z->t,z->v,DOWN);
    mpfr_add(z->lo,z->lo,z->w,DOWN);
    if(inexact) mpfr_nextabove(z->t);
    mpfr_mul(z->w,z->t,z->v,UP);
    mpfr_add(z->hi,z->hi,z->w,UP);
}

static int attempt(const float *data,size_t n,cr_gamma_result *r,mpfr_prec_t p) {
    work z;
    mpfr_init2(z.sum,384);
    mpfr_init2(z.n,64);
    mpfr_inits2(p,z.lo,z.hi,z.b,z.x,z.t,z.v,z.w,(mpfr_ptr)0);
    mpfr_set_ui(z.sum,0,NEAR);
    mpfr_set_ui(z.lo,0,NEAR);
    mpfr_set_ui(z.hi,0,NEAR);
    mpfr_set_uj(z.n,n,NEAR);
    /* Small bounded histogram. Collisions flush a group without losing data. */
    struct entry { uint32_t key; size_t count; } bins[64];
    for(unsigned i=0;i<64;i++) bins[i].count=0;
    for(size_t i=0;i<n;i++) {
        uint32_t key=(word){.f=data[i]}.u;
        unsigned slot=(key*2654435761u)>>26;
        struct entry *e=&bins[slot];
        if(e->count && e->key!=key) {
            accumulate(&z,e->key,e->count);
            e->count=0;
        }
        e->key=key;
        ++e->count;
    }
    for(unsigned i=0;i<64;i++)
        if(bins[i].count) accumulate(&z,bins[i].key,bins[i].count);
    mpfr_div(z.lo,z.lo,z.n,DOWN);
    mpfr_div(z.hi,z.hi,z.n,UP);
    mpfr_div(z.x,z.sum,z.n,DOWN);
    mpfr_log(z.v,z.x,DOWN);
    mpfr_sub(z.v,z.v,z.hi,DOWN);
    mpfr_div(z.x,z.sum,z.n,UP);
    mpfr_log(z.w,z.x,UP);
    mpfr_sub(z.hi,z.w,z.lo,UP);
    mpfr_set(z.lo,z.v,NEAR);
    r->nearest=0;
    int ok=locate(&z,CR_SHAPE,&r->shape,&r->nearest,p==768)
        && locate(&z,CR_RATE,&r->rate,&r->nearest,p==768)
        && locate(&z,CR_SCALE,&r->scale,&r->nearest,p==768);
    mpfr_clears(z.sum,z.n,z.lo,z.hi,z.b,z.x,z.t,z.v,z.w,(mpfr_ptr)0);
    return ok;
}

FIT_API int cr_gamma_fit_f32(const float *data,size_t n,cr_gamma_result *out) {
    if(!data || !n || !out) return CR_INVALID;
    int different=0;
    for(size_t i=0;i<n;i++) {
        uint32_t k=(word){.f=data[i]}.u;
        if(!k || k>=INF_BITS) return CR_INVALID;
        different |= k!=(word){.f=data[0]}.u;
    }
    if(!different) return CR_CONSTANT;
    cr_gamma_result r;
#if !defined(CR_TEST_FALLBACK) && !defined(CR_MPFR_ONLY)
    if(fast_fit(data,n,&r)) { *out=r; return CR_OK; }
#endif
    if(!attempt(data,n,&r,128) && !attempt(data,n,&r,768)) return CR_INTERNAL;
    *out=r;
    return CR_OK;
}
