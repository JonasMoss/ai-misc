#include "../common/cell.h"
#include "../common/digamma64.h"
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

static int beta_candidate(double m,double v,double L,double M,int half,uint32_t *alpha,uint32_t *beta) {
    if(!(v>0)) return 0;
    double k=m*(1-m)/v-1;
    double a=m*k,b=(1-m)*k;
    for(int it=0;it<24;it++) {
        if(!(a>0x1p-12 && b>0x1p-12 && a<0x1p30 && b<0x1p30)) return 0;
        double A,B,C;
        double S=psi(a+b,&C);
        double F=S-psi(a,&A)+L,H=S-psi(b,&B)+M;
        if(F<1e-11 && F> -1e-11 && H<1e-11 && H> -1e-11) {
            estimate u,w;
            if(!rounding_cell(a,half,&u) || !rounding_cell(b,half,&w)) return 0;
            double ea=1+1/a-L,eb=1+1/b-M;
            double va=(B-C)*ea+C*eb,vb=(A-C)*eb+C*ea;
            if(beta_corner(a,b,va,vb,L,M,u.lo,w.lo,-1) &&
               beta_corner(a,b,va,vb,L,M,u.hi,w.hi,1)) {
                *alpha=u.bits; *beta=w.bits;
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
