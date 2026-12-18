/* Binary64 two-corner filter. Failure always restarts from the raw observations. */
#include "gamma_math.h"
#ifdef CR_AVX2
#include "avx2_log.h"
#endif

typedef struct { double sum,second,L,M; } beta_stats;

static beta_stats beta_reduce(const float *data,size_t n) {
#ifdef CR_AVX2
    if(n>96) {
        size_t mid=(n/2)&~(size_t)15;
#else
    if(n>32) {
        size_t mid=n/2;
#endif
        beta_stats a=beta_reduce(data,mid),b=beta_reduce(data+mid,n-mid);
        return (beta_stats){a.sum+b.sum,a.second+b.second,a.L+b.L,a.M+b.M};
    }
    size_t i=0;
#ifdef CR_AVX2
    __m256d sum=_mm256_setzero_pd(),sq=sum,l=sum,m=sum;
    for(;i+4<=n;i+=4) {
        __m256d x=_mm256_cvtps_pd(_mm_loadu_ps(data+i));
        sum=_mm256_add_pd(sum,x);
        sq=_mm256_add_pd(sq,_mm256_mul_pd(x,x));
        l=_mm256_add_pd(l,four_logs(x));
        m=_mm256_add_pd(m,four_logs(_mm256_sub_pd(_mm256_set1_pd(1),x)));
    }
    beta_stats s={horizontal(sum),horizontal(sq),horizontal(l),horizontal(m)};
#else
    beta_stats s={0,0,0,0};
#endif
    for(;i<n;i++) {
        double x=data[i];
        s.sum+=x;
        s.second+=x*x;
        s.L+=ln_pos(x);
        s.M+=ln_pos(1-x);
    }
    return s;
}

/* Shift to at least 16. Only psi participates in acceptance. */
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

/* Move along inverse information times the score error scales, up to
   7/8 of the distance to the first
   rounding boundary. Check actual coordinates after rounding. */
static int beta_corner(double a,double b,double da,double db,double L,double M,
                       double edge_a,double edge_b,int dir) {
    double ta=dir*(edge_a-a)/da,tb=dir*(edge_b-b)/db;
    double t=.875*(ta<tb?ta:tb);
    double x=a+dir*t*da,y=b+dir*t*db;
    if(!(dir*(x-a)>0 && dir*(y-b)>0 && dir*(edge_a-x)>0 && dir*(edge_b-y)>0))
        return 0;
    double S=psi(x+y,NULL);
    double F=S-psi(x,NULL)+L,H=S-psi(y,NULL)+M;
    return -dir*F>0x1p-40*(1+1/x-L) && -dir*H>0x1p-40*(1+1/y-M);
}

static int beta_fast(const float *data,size_t n,cr_beta_result *out) {
    beta_stats z=beta_reduce(data,n);
    double m=z.sum/n,v=z.second/n-m*m,L=z.L/n,M=z.M/n;
    if(!(v>0)) return 0;
    double k=m*(1-m)/v-1;
    double a=m*k,b=(1-m)*k;
    for(int it=0;it<24;it++) {
        if(!(a>0x1p-12 && b>0x1p-12 && a<0x1p30 && b<0x1p30)) return 0;
        double A,B,C;
        double S=psi(a+b,&C);
        double F=S-psi(a,&A)+L,H=S-psi(b,&B)+M;
        if(F<1e-11 && F> -1e-11 && H<1e-11 && H> -1e-11) {
            word u={.f=(float)a},w={.f=(float)b};
            double ea=1+1/a-L,eb=1+1/b-M;
            double va=(B-C)*ea+C*eb,vb=(A-C)*eb+C*ea;
            if(beta_corner(a,b,va,vb,L,M,boundary(u.k-1),boundary(w.k-1),-1) &&
               beta_corner(a,b,va,vb,L,M,boundary(u.k),boundary(w.k),1)) {
                *out=(cr_beta_result){u.f,w.f};
                return 1;
            }
            if(F<1e-14 && F> -1e-14 && H<1e-14 && H> -1e-14) return 0;
        }
        double det=A*B-C*(A+B);
        if(!(det>0)) return 0;
        double da=((B-C)*F+C*H)/det,db=((A-C)*H+C*F)/det;
        for(int j=0;j<32 && (a+da<=0 || b+db<=0);j++) {
            da*=.5;
            db*=.5;
        }
        a+=da;
        b+=db;
    }
    return 0;
}
