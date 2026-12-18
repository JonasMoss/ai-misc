#include "cr_beta_fit.h"
#include <stdint.h>
#include <float.h>
#include <mpfr.h>
_Static_assert(sizeof(size_t)<=8 && sizeof(float)==4 && FLT_RADIX==2 &&
    FLT_MANT_DIG==24 && FLT_MAX_EXP==128 && DBL_MANT_DIG>=53,"IEEE formats required");
#define R MPFR_RNDN
#define D MPFR_RNDD
#define U MPFR_RNDU
typedef union {float f; uint32_t k;} word;
enum { INF=0x7f800000 };
typedef struct {
    mpfr_t a,b,lo[2],hi[2],x,y,z,t,s,A,B,C,det,f,g,da,db,l,m,h,k,N;
} work;

/* For a fixed corner, bound both scores in the requested direction.
   The data terms are means of log x and log(1-x), hence negative. */
static int corner(work *w,mpfr_srcptr a,mpfr_srcptr b,mpfr_rnd_t dir) {
    mpfr_rnd_t rev=dir==D ? U:D;
    mpfr_add(w->s,a,b,dir);
    mpfr_digamma(w->t,w->s,dir);
    for(int i=0;i<2;i++) {
        mpfr_digamma(w->x,i?b:a,rev);
        mpfr_sub(w->x,w->t,w->x,dir);
        mpfr_add(w->x,w->x,dir==D?w->lo[i]:w->hi[i],dir);
        if(dir==D ? !(mpfr_sgn(w->x)>0) : !(mpfr_sgn(w->x)<0)) return 0;
    }
    return 1;
}

static double boundary(uint32_t j) {
    double a=(word){.k=j}.f;
    double b=j+1==INF ? 0x1p128:(word){.k=j+1}.f;
    return .5*(a+b);
}

static int cell(mpfr_srcptr l,mpfr_srcptr h,float candidate) {
    uint32_t j=(word){.f=candidate}.k;
    return j<=INF && mpfr_sgn(l)>0 && mpfr_less_p(l,h) &&
        (!j || mpfr_cmp_d(l,boundary(j-1))>0) &&
        (j==INF || mpfr_cmp_d(h,boundary(j))<0);
}

/* The rest of the solver generates proposals only. Finite differences
   for trigamma never participate in a proof of a rounding decision. */
static void tri(work *w,mpfr_ptr v,mpfr_srcptr x) {
    mpfr_div_2ui(w->z,x,160,R);
    mpfr_add(w->y,x,w->z,R);
    mpfr_digamma(v,w->y,R);
    mpfr_digamma(w->t,x,R);
    mpfr_sub(v,v,w->t,R);
    mpfr_div(v,v,w->z,R);
}

static int certify(work *w,cr_beta_result *out) {
    float a=mpfr_get_flt(w->a,R), b=mpfr_get_flt(w->b,R);
    for(int j=36;j<=196;j+=32) {
        mpfr_set_ui_2exp(w->z,1,-j,R);
        mpfr_div(w->x,w->z,w->A,R);
        mpfr_div(w->y,w->z,w->B,R);
        mpfr_sub(w->l,w->a,w->x,D);
        mpfr_add(w->h,w->a,w->x,U);
        mpfr_sub(w->m,w->b,w->y,D);
        mpfr_add(w->k,w->b,w->y,U);
        if(cell(w->l,w->h,a) && cell(w->m,w->k,b) &&
           corner(w,w->l,w->m,D) && corner(w,w->h,w->k,U)) {
            *out=(cr_beta_result){a,b};
            return 1;
        }
    }
    return 0;
}

static void statistics(work *w,const float *data,size_t n) {
    mpfr_set_uj(w->N,n,R);
    mpfr_set_zero(w->a,1);
    mpfr_set_zero(w->b,1);
    for(int j=0;j<2;j++) {
        mpfr_set_zero(w->lo[j],1);
        mpfr_set_zero(w->hi[j],1);
    }
    /* Two-valued samples need only two weighted contributions. */
    float pair[2]={data[0],data[0]};
    size_t counts[2]={0,0};
    size_t scan=0;
    for(;scan<n;scan++) {
        if(data[scan]==pair[0]) counts[0]++;
        else {
            if(counts[1] && data[scan]!=pair[1]) break;
            pair[1]=data[scan];
            counts[1]++;
        }
    }
    int grouped=scan==n && counts[1]!=0;
    for(size_t i=0;i<(grouped?2:n);i++) {
        mpfr_set_d(w->x,grouped?pair[i]:data[i],R);
        mpfr_sqr(w->y,w->x,R);
        if(grouped) {
            mpfr_set_uj(w->z,counts[i],R);
            mpfr_mul(w->y,w->y,w->z,R);
            mpfr_mul(w->t,w->x,w->z,R);
        }
        mpfr_add(w->a,w->a,grouped?w->t:w->x,R);
        mpfr_add(w->b,w->b,w->y,R);
        for(int j=0;j<2;j++) {
            if(j) mpfr_ui_sub(w->x,1,w->x,R); /* exact at 384 bits */
            int inexact=mpfr_log(w->y,w->x,D);
            if(grouped) mpfr_mul(w->t,w->y,w->z,D);
            mpfr_add(w->lo[j],w->lo[j],grouped?w->t:w->y,D);
            if(inexact) mpfr_nextabove(w->y);
            if(grouped) mpfr_mul(w->y,w->y,w->z,U);
            mpfr_add(w->hi[j],w->hi[j],w->y,U);
        }
    }
    for(int j=0;j<2;j++) {
        mpfr_div(w->lo[j],w->lo[j],w->N,D);
        mpfr_div(w->hi[j],w->hi[j],w->N,U);
    }
}

static int solve(work *w,const float *data,size_t n,cr_beta_result *out) {
    statistics(w,data,n);
    /* Moment seed: concentration = (sum x - sum x^2)/(n variance). */
    mpfr_sub(w->x,w->a,w->b,R);
    mpfr_sqr(w->y,w->a,R);
    mpfr_div(w->y,w->y,w->N,R);
    mpfr_sub(w->y,w->b,w->y,R);
    if(mpfr_sgn(w->y)<=0) return BETA_UNRESOLVED;
    mpfr_div(w->z,w->x,w->y,R);
    mpfr_div(w->a,w->a,w->N,R);
    mpfr_ui_sub(w->b,1,w->a,R);
    mpfr_mul(w->a,w->a,w->z,R);
    mpfr_mul(w->b,w->b,w->z,R);
    if(mpfr_cmp_d(w->a,.001)<0) mpfr_set_d(w->a,.001,R);
    if(mpfr_cmp_d(w->b,.001)<0) mpfr_set_d(w->b,.001,R);

    for(int it=0;it<96;it++) {
        tri(w,w->A,w->a);
        tri(w,w->B,w->b);
        if(certify(w,out)) return BETA_OK;
        mpfr_add(w->s,w->a,w->b,R);
        tri(w,w->C,w->s);
        mpfr_digamma(w->t,w->s,R);
        mpfr_digamma(w->x,w->a,R);
        mpfr_sub(w->f,w->t,w->x,R);
        mpfr_add(w->f,w->f,w->lo[0],R);
        mpfr_digamma(w->x,w->b,R);
        mpfr_sub(w->g,w->t,w->x,R);
        mpfr_add(w->g,w->g,w->lo[1],R);
        mpfr_mul(w->det,w->A,w->B,R);
        mpfr_add(w->x,w->A,w->B,R);
        mpfr_mul(w->x,w->x,w->C,R);
        mpfr_sub(w->det,w->det,w->x,R);
        if(mpfr_sgn(w->det)<=0) break;
        mpfr_sub(w->x,w->B,w->C,R);
        mpfr_mul(w->x,w->x,w->f,R);
        mpfr_mul(w->y,w->C,w->g,R);
        mpfr_add(w->da,w->x,w->y,R);
        mpfr_div(w->da,w->da,w->det,R);
        mpfr_sub(w->x,w->A,w->C,R);
        mpfr_mul(w->x,w->x,w->g,R);
        mpfr_mul(w->y,w->C,w->f,R);
        mpfr_add(w->db,w->x,w->y,R);
        mpfr_div(w->db,w->db,w->det,R);
        for(int j=0;;j++) {
            mpfr_add(w->x,w->a,w->da,R);
            mpfr_add(w->y,w->b,w->db,R);
            if(mpfr_sgn(w->x)>0 && mpfr_sgn(w->y)>0) break;
            if(j==128) return BETA_UNRESOLVED;
            mpfr_div_2ui(w->da,w->da,1,R);
            mpfr_div_2ui(w->db,w->db,1,R);
        }
        mpfr_set(w->a,w->x,R);
        mpfr_set(w->b,w->y,R);
    }
    return BETA_UNRESOLVED;
}

#define VARIABLES w.a,w.b,w.lo[0],w.lo[1],w.hi[0],w.hi[1],w.x,w.y,w.z,w.t,w.s,w.A,w.B,w.C,w.det,w.f,w.g,w.da,w.db,w.l,w.m,w.h,w.k,w.N,(mpfr_ptr)0
#include "beta_profile.h"

#if !defined(CR_TEST_BETA_PROFILE) && !defined(CR_BETA_MPFR_ONLY)
#include "fast_beta.h"
#endif

static int fit_impl(const float *data,size_t n,cr_beta_result *out,unsigned *nearest) {
    if(!data || !out || !n) return BETA_INVALID;
    uint32_t different=0,invalid=0;
    for(size_t i=0;i<n;i++) {
        uint32_t k=(word){.f=data[i]}.k;
        invalid|=(k-1u)>=0x3f7fffffu;
        different|=k^(word){.f=data[0]}.k;
    }
    if(invalid) return BETA_INVALID;
    if(!different) return BETA_CONSTANT;
    cr_beta_result result;
    unsigned mask=3;
#if !defined(CR_TEST_BETA_PROFILE) && !defined(CR_BETA_MPFR_ONLY)
    if(beta_fast(data,n,&result)) {
        *out=result;
        if(nearest) *nearest=mask;
        return BETA_OK;
    }
#endif
    int status=BETA_UNRESOLVED;
#ifndef CR_TEST_BETA_PROFILE
    work w;
    mpfr_inits2(384,VARIABLES);
    status=solve(&w,data,n,&result);
    mpfr_clears(VARIABLES);
#endif
    if(status!=BETA_OK)
        status=fallback(data,n,&result,&mask);
    if(status!=BETA_OK || (!nearest && mask!=3)) return BETA_UNRESOLVED;
    *out=result;
    if(nearest) *nearest=mask;
    return BETA_OK;
}

BETA_API int cr_beta_fit_f32(const float *data,size_t n,cr_beta_result *out) {
    return fit_impl(data,n,out,NULL);
}
BETA_API int cr_beta_fit_round_f32(const float *data,size_t n,cr_beta_result *out,unsigned *nearest) {
    if(!nearest) return BETA_INVALID;
    return fit_impl(data,n,out,nearest);
}
