/* For each t, table stores floor(2^112 (12 - log(t))).
   The two independent sums fit in 128 bits even for SIZE_MAX samples. */
#include "beta_candidate.h"
#include "gamma_sign.h"
typedef unsigned __int128 wide;
typedef struct {uint64_t lo,hi;} log_pair;
#include "half_logs.h"
typedef struct {wide lo,hi;} log_sum;
typedef struct {log_sum L,M; wide sum,square;} half_stats;
extern void *calloc(size_t,size_t);
extern void free(void*);

static inline void add_pair(log_sum *s,log_pair v,size_t count) {
    s->lo+=(wide)v.lo*count;
    s->hi+=(wide)v.hi*count;
}

static inline void contribute(half_stats *s,unsigned k,size_t count,int beta) {
    unsigned e=k>>10;
    uint64_t u=((uint64_t)((k&1023)+(e?1024:0)))<<(e?e-1:0);
    s->sum+=(wide)u*count;
    add_pair(&s->L,half_logs[k-1],count);
    if(beta) {
        s->square+=(wide)(u*u)*count;
        add_pair(&s->M,half_logs[0x7bff+k-1],count);
    }
}

/* Skip histogram initialization for short arrays. Allocation failure
   simply selects the streaming algorithm with identical integer sums. */
static void tally(half_stats *s,const unsigned char *data,size_t n,int beta) {
    size_t length=beta?0x3c00:0x7c00;
    size_t *bins=n>=2*length ? calloc(length,sizeof(size_t)):NULL;
    for(size_t i=0;i<n;i++) {
        unsigned k=data[2*i]|((unsigned)data[2*i+1]<<8);
        if(bins) bins[k]++;
        else contribute(s,k,1,beta);
    }
    if(bins) {
        for(unsigned k=1;k<length;k++) if(bins[k]) contribute(s,k,bins[k],beta);
        free(bins);
    }
}

static double approx(wide u) {
    return (double)(uint64_t)(u>>64)*0x1p64+(double)(uint64_t)u;
}

static double log_mean(log_sum v,size_t n) {
    return 12-(approx(v.hi)*0x1p-48+approx(v.lo)*0x1p-112)/(double)n;
}

static void wide_set(mpfr_ptr x,wide v) {
    mpfr_set_uj(x,(uint64_t)(v>>64),R);
    mpfr_mul_2ui(x,x,32,R);
    mpfr_add_ui(x,x,(uint32_t)(v>>32),R);
    mpfr_mul_2ui(x,x,32,R);
    mpfr_add_ui(x,x,(uint32_t)v,R);
}

/* Form bounds on a sum, without division by n. A 160-bit pass
   can represent each limb sum, but the combined sum needs direction. */
static void enclose_logs(mpfr_ptr lo,mpfr_ptr hi,mpfr_ptr t,mpfr_srcptr n,log_sum v) {
    wide_set(hi,v.hi);
    mpfr_mul_2ui(hi,hi,64,R);
    wide_set(t,v.lo);
    mpfr_add(lo,hi,t,U);
    mpfr_add(hi,hi,t,D);
    mpfr_add(lo,lo,n,U);
    mpfr_div_2ui(lo,lo,112,U);
    mpfr_div_2ui(hi,hi,112,D);
    mpfr_mul_ui(t,n,12,R);
    mpfr_sub(lo,t,lo,D);
    mpfr_sub(hi,t,hi,U);
}

typedef struct {double m,sq,L,M;} summaries;

/* For binary32 to binary16. Reads packed little-endian words, even
   for unaligned buffers. The moments only seed Beta's iteration. */
static summaries reduce32(const unsigned char *data,size_t n,int beta) {
    if(n>32) {
        size_t h=n/2;
        summaries a=reduce32(data,h,beta),b=reduce32(data+4*h,n-h,beta);
        return (summaries){a.m+b.m,a.sq+b.sq,a.L+b.L,a.M+b.M};
    }
    summaries z={0};
    for(size_t i=0;i<n;i++) {
        uint32_t k=(uint32_t)read_word(data,i,ieee(32));
        double x=(F32){.u=k}.f;
        z.m+=x;
        z.L+=ln_pos(x);
        if(beta) {z.sq+=x*x; z.M+=ln_pos(1-x);}
    }
    return z;
}

static int filter_mixed(const search *s,const half_stats *stats,int beta,cr_mixed_result *out) {
    size_t n=s->n;
    int half=s->output.bytes==2;
    double m,L,M,sq;
    if(stats) {
        m=approx(stats->sum)*0x1p-24/n;
        L=log_mean(stats->L,n);
        M=log_mean(stats->M,n);
        sq=approx(stats->square)*0x1p-48/n;
    } else {
        summaries z=reduce32(s->data,n,beta);
        m=z.m/n; L=z.L/n; M=z.M/n; sq=z.sq/n;
    }
    cr_mixed_result r={.precision=53,.nearest=beta?3:7};
    if(beta) {
        uint32_t a,b;
        if(!beta_candidate(m,sq-m*m,L,M,half,&a,&b)) return 0;
        r.bits[0]=a; r.bits[1]=b;
    } else {
        double d=ln_pos(m)-L;
        if(!(d>0x1p-37 && d<256)) return 0;
        double w=d*(1+1/(1+d));
        for(int j=0;j<5;j++) w=step(w,d);
        double estimates[3]={1/w,(1/w)/m,w*m};
        for(unsigned i=0;i<3;i++) {
            estimate cell;
            if(!rounding_cell(estimates[i],half,&cell) ||
               fast_sign(1u<<i,cell.lo,m,d,0x1p-37)!=1 ||
               fast_sign(1u<<i,cell.hi,m,d,0x1p-37)!=-1) return 0;
            r.bits[i]=cell.bits;
        }
    }
    *out=r;
    return 1;
}
