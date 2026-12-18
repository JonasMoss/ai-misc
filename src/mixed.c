#include "cr_mixed.h"
#include "cr_gamma_fit.h"
#include <mpfr.h>
#define R MPFR_RNDN
#define D MPFR_RNDD
#define U MPFR_RNDU
#define DOWN D
#define UP U
#define NEAR R
#include "gamma_bound.h"
#include "beta_side.h"

_Static_assert(sizeof(size_t)<=8,"64 bit count limit");
typedef struct { unsigned bytes,frac,bias; uint64_t inf; } format;
static format ieee(unsigned bits) {
    switch(bits) {
    case 16: return (format){2,10,15,0x7c00};
    case 32: return (format){4,23,127,0x7f800000};
    case 64: return (format){8,52,1023,UINT64_C(0x7ff0000000000000)};
    default: return (format){0};
    }
}
static uint64_t read_word(const unsigned char *p,size_t i,format f) {
    uint64_t k=0;
    for(unsigned j=0;j<f.bytes;j++) k|=(uint64_t)p[i*f.bytes+j]<<(8*j);
    return k;
}

/* Set the exact value or the midpoint above it. At the largest finite
   word the same successor-spacing formula gives the overflow boundary. */
static void decode(mpfr_ptr x,uint64_t k,format f,int mid) {
    uint64_t hidden=UINT64_C(1)<<f.frac;
    int exp=(int)(k>>f.frac);
    uint64_t sig=(k&(hidden-1))+(exp?hidden:0);
    int power=(exp?exp:1)-(int)f.bias-(int)f.frac;
    if(mid) {sig=2*sig+1; --power;}
    mpfr_set_uj(x,sig,R);
    mpfr_mul_2si(x,x,power,R);
}

typedef struct {
    format input,output;
    const unsigned char *data;
    size_t n;
    mpfr_prec_t p;
    unsigned index;
    int last;
    gamma_work *gamma;
    beta_work *beta;
} search;

#include "half_stats.h"

static int compare(search *s,uint64_t k,int mid) {
    if(s->beta) {
        decode(s->beta->a,k,s->output,mid);
        return beta_side_at(s->beta,s->index,s->p,-1077,2101);
    }
    gamma_work *w=s->gamma;
    decode(w->b,k,s->output,mid);
    int sign=s->index==2 ? -1:1;
    gamma_bound(w,1u<<s->index,D);
    if(mpfr_sgn(w->v)>0) return sign;
    gamma_bound(w,1u<<s->index,U);
    return mpfr_sgn(w->v)<0 ? -sign:0;
}

#if !defined(CR_TEST_MIXED_TIE) && !defined(CR_MIXED_REFERENCE)
#include "predict64.h"
#define TRY64(expr) (s->output.bytes==8 && s->input.bytes<=4 && s->p==160 && (expr))
#else
#define TRY64(expr) 0
#endif

static int locate(search *s,cr_mixed_result *r) {
    uint64_t l=0,h=s->output.inf;
    while(l<h) {
        uint64_t j=l+(h-l)/2;
        int sign=compare(s,j,1);
#ifdef CR_TEST_MIXED_TIE
        if(h-l<=2 && (!j || compare(s,j,0)==1) &&
           (j+1==s->output.inf || compare(s,j+1,0)==-1)) {
            r->bits[s->index]=j+(j&1);
            return 1;
        }
#endif
        if(sign>0) l=j+1;
        else if(sign<0) h=j;
        else {
            if(!s->last || (j && compare(s,j,0)!=1) ||
               (j+1<s->output.inf && compare(s,j+1,0)!=-1)) return 0;
            r->bits[s->index]=j+(j&1);
            return 1;
        }
    }
    r->nearest|=1u<<s->index;
    r->bits[s->index]=l;
    return 1;
}

static void add_log(mpfr_ptr lo,mpfr_ptr hi,mpfr_ptr t,mpfr_srcptr x,int complement) {
    int inexact=complement ? mpfr_log1p(t,x,D):mpfr_log(t,x,D);
    mpfr_add(lo,lo,t,D);
    if(inexact) mpfr_nextabove(t);
    mpfr_add(hi,hi,t,U);
}

static int gamma_attempt(search *s,cr_mixed_result *r,const half_stats *stats) {
    gamma_work z;
    s->gamma=&z;
    /* The largest positive binary64 sum in units of 2^-1074 fits 2162 bits. */
    mpfr_init2(z.sum,2162);
    mpfr_inits2(s->p,z.n,z.lo,z.hi,z.x,z.b,z.t,z.v,z.w,(mpfr_ptr)0);
    mpfr_set_uj(z.n,s->n,R);
    mpfr_set_zero(z.sum,1);
    mpfr_set_zero(z.lo,1);
    mpfr_set_zero(z.hi,1);
    if(stats) {
        wide_set(z.sum,stats->sum);
        mpfr_div_2ui(z.sum,z.sum,24,R);
        enclose_logs(z.lo,z.hi,z.t,z.n,stats->L);
    } else for(size_t i=0;i<s->n;i++) {
        decode(z.x,read_word(s->data,i,s->input),s->input,0);
        mpfr_add(z.sum,z.sum,z.x,R);
        add_log(z.lo,z.hi,z.t,z.x,0);
    }
    mpfr_div(z.lo,z.lo,z.n,D);
    mpfr_div(z.hi,z.hi,z.n,U);
    mpfr_div(z.x,z.sum,z.n,D);
    mpfr_log(z.v,z.x,D);
    mpfr_sub(z.v,z.v,z.hi,D);
    mpfr_div(z.x,z.sum,z.n,U);
    mpfr_log(z.w,z.x,U);
    mpfr_sub(z.hi,z.w,z.lo,U);
    mpfr_set(z.lo,z.v,R);
    int ok=1;
    if(!TRY64(predict_gamma(s,r))) {
        for(s->index=0;s->index<3 && ok;s->index++) ok=locate(s,r);
    }
    mpfr_clears(z.sum,z.n,z.lo,z.hi,z.x,z.b,z.t,z.v,z.w,(mpfr_ptr)0);
    s->gamma=NULL;
    return ok;
}

static int beta_attempt(search *s,cr_mixed_result *r,const half_stats *stats) {
    beta_work w;
    s->beta=&w;
    mpfr_inits2(s->p,BETA_VARIABLES);
    mpfr_set_uj(w.N,s->n,R);
    for(int j=0;j<2;j++) {
        mpfr_set_zero(w.lo[j],1);
        mpfr_set_zero(w.hi[j],1);
    }
    if(stats) {
        enclose_logs(w.lo[0],w.hi[0],w.t,w.N,stats->L);
        enclose_logs(w.lo[1],w.hi[1],w.t,w.N,stats->M);
    } else for(size_t i=0;i<s->n;i++) {
        decode(w.x,read_word(s->data,i,s->input),s->input,0);
        add_log(w.lo[0],w.hi[0],w.y,w.x,0);
        /* Never round 1-x to one before taking its log. */
        mpfr_neg(w.x,w.x,R);
        add_log(w.lo[1],w.hi[1],w.y,w.x,1);
    }
    for(int j=0;j<2;j++) {
        mpfr_div(w.lo[j],w.lo[j],w.N,D);
        mpfr_div(w.hi[j],w.hi[j],w.N,U);
    }
    int ok=1;
    if(!TRY64(predict_beta(s,r,stats))) {
        for(s->index=0;s->index<2 && ok;s->index++) ok=locate(s,r);
    }
    mpfr_clears(BETA_VARIABLES);
    s->beta=NULL;
    return ok;
}

MIX_API int cr_fit_mixed(unsigned model,const void *data,size_t n,
                         unsigned ib,unsigned ob,cr_mixed_result *out) {
    search s={.input=ieee(ib),.output=ieee(ob),.data=data,.n=n};
    if((model!=MIX_GAMMA && model!=MIX_BETA) || !out || !data || !n ||
       !s.input.bytes || !s.output.bytes || n>SIZE_MAX/s.input.bytes) return MIX_INVALID;
    uint64_t limit=model==MIX_GAMMA ? s.input.inf:((uint64_t)s.input.bias<<s.input.frac);
    uint64_t first=read_word(data,0,s.input);
    int different=0;
    for(size_t i=0;i<n;i++) {
        uint64_t k=read_word(data,i,s.input);
        if(!k || k>=limit) return MIX_INVALID;
        different|=k!=first;
    }
    if(!different) return MIX_CONSTANT;
    half_stats totals={0};
    const half_stats *stats=NULL;
#if !defined(CR_TEST_MIXED_TIE) && !defined(CR_MIXED_REFERENCE)
    if(ib==16) {
        tally(&totals,s.data,n,model==MIX_BETA);
        stats=&totals;
    }
    if(((ib==16 && ob<=32) || (ib==32 && ob==16)) &&
       filter_mixed(&s,stats,model==MIX_BETA,out)) return MIX_OK;
#endif
    const int precision[]={160,384,1024,2304,4608,8192,16384,32768};
    for(unsigned i=0;i<sizeof(precision)/sizeof(*precision);i++) {
        s.p=precision[i];
        s.last=s.p==(model==MIX_GAMMA ? 8192 : 32768);
        cr_mixed_result result={.precision=precision[i]};
        if(model==MIX_GAMMA ? gamma_attempt(&s,&result,stats):beta_attempt(&s,&result,stats)) {
            *out=result;
            return MIX_OK;
        }
        stats=NULL; /* Refinement needs narrower logs than the table. */
        if(s.last) break;
    }
    return MIX_UNRESOLVED;
}
