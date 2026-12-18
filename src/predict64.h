/* Predictions only. A failed prediction never narrows the fallback search. */
typedef struct {double hi,lo;} dd_guess;
static dd_guess corrected(double x,double delta) {
    double h=x+delta,b=h-x;
    return (dd_guess){h,(x-(h-b))+(delta-b)};
}
static void unpack_guess(mpfr_ptr x,dd_guess g,mpfr_ptr tmp) {
    mpfr_set_d(x,g.hi,R);
    mpfr_set_d(tmp,g.lo,R);
    mpfr_add(x,x,tmp,R);
}

static int predict_gamma(search *s,cr_mixed_result *r) {
    gamma_work *w=s->gamma;
    double d=mpfr_get_d(w->lo,R);
    if(!(d>0x1p-30 && d<256)) return 0;
    double t=d*(1+1/(1+d));
    for(int i=0;i<6;i++) t=step(t,d);
    double x=1/t,A;
    if(!(x>0x1p-12 && x<0x1p30)) return 0;
    psi(x,&A);
    mpfr_set_d(w->b,x,R);
    gamma_bound(w,CR_SHAPE,D);
    dd_guess g=corrected(x,mpfr_get_d(w->v,R)/(A-1/x));
    if(!(g.hi>0 && g.hi<0x1p31)) return 0;
    unpack_guess(w->x,g,w->t);
    mpfr_mul(w->v,w->x,w->n,R);
    mpfr_div(w->t,w->v,w->sum,R);
    mpfr_div(w->b,w->sum,w->v,R);
    double guess[]={g.hi,mpfr_get_d(w->t,R),mpfr_get_d(w->b,R)};
    for(s->index=0;s->index<3;s->index++) {
        uint64_t k=(F64){.d=guess[s->index]}.u;
        if(!k || k>=s->output.inf || compare(s,k-1,1)!=1 || compare(s,k,1)!=-1) return 0;
        r->bits[s->index]=k;
    }
    r->nearest=7;
    return 1;
}

/* Bound both scores from below at the lower corner and above at
   the upper corner. The sum argument follows the score direction. */
static void scores64(beta_work *w,mpfr_rnd_t dir) {
    mpfr_rnd_t rev=dir==D?U:D;
    mpfr_add(w->s,w->a,w->b,dir);
    mpfr_digamma(w->s,w->s,dir);
    mpfr_digamma(w->x,w->a,rev);
    mpfr_digamma(w->y,w->b,rev);
    mpfr_sub(w->f,w->s,w->x,dir);
    mpfr_sub(w->g,w->s,w->y,dir);
    mpfr_add(w->f,w->f,dir==D?w->lo[0]:w->hi[0],dir);
    mpfr_add(w->g,w->g,dir==D?w->lo[1]:w->hi[1],dir);
}

static int predict_beta(search *s,cr_mixed_result *r,const half_stats *stats) {
    beta_work *w=s->beta;
    double m,q;
    if(stats) {
        m=approx(stats->sum)*0x1p-24/s->n;
        q=approx(stats->square)*0x1p-48/s->n;
    } else {
        summaries z=reduce32(s->data,s->n,1);
        m=z.m/s->n; q=z.sq/s->n;
    }
    if(!(q>m*m)) return 0;
    double k=m*(1-m)/(q-m*m)-1,a=m*k,b=(1-m)*k;
    double L=mpfr_get_d(w->lo[0],R),M=mpfr_get_d(w->lo[1],R);
    for(int i=0;i<24;i++) {
        if(!(a>0x1p-12 && b>0x1p-12 && a<0x1p30 && b<0x1p30)) return 0;
        double A,B,C,S=psi(a+b,&C);
        double F=S-psi(a,&A)+L,H=S-psi(b,&B)+M;
        double det=A*B-C*(A+B);
        if(!(det>0)) return 0;
        int refine=F<1e-14 && F> -1e-14 && H<1e-14 && H> -1e-14;
        if(refine) {
            mpfr_set_d(w->a,a,R);
            mpfr_set_d(w->b,b,R);
            scores64(w,D);
            F=mpfr_get_d(w->f,R);
            H=mpfr_get_d(w->g,R);
        }
        double da=((B-C)*F+C*H)/det,db=((A-C)*H+C*F)/det;
        if(!refine) {
            for(int j=0;j<32 && (a+da<=0 || b+db<=0);j++) {da*=.5; db*=.5;}
            a+=da; b+=db;
            continue;
        }
        dd_guess g[]={corrected(a,da),corrected(b,db)};
        mpfr_ptr point[]={w->a,w->b},lower[]={w->l,w->m};
        for(int side=0;side<2;side++) {
            for(int j=0;j<2;j++) {
                uint64_t word=(F64){.d=g[j].hi}.u;
                if(!word || word>=s->output.inf) return 0;
                unpack_guess(point[j],g[j],w->t);
                mpfr_div_2ui(w->t,point[j],74,R);
                if(side) mpfr_add(point[j],point[j],w->t,R);
                else mpfr_sub(point[j],point[j],w->t,R);
                decode(w->t,word-1+side,s->output,1);
                if(!side) {
                    if(!mpfr_greater_p(point[j],w->t)) return 0;
                    mpfr_set(lower[j],point[j],R);
                } else if(!mpfr_less_p(point[j],w->t) ||
                          !mpfr_greater_p(point[j],lower[j])) return 0;
                r->bits[j]=word;
            }
            scores64(w,side?U:D);
            int sign=side?-1:1;
            if(sign*mpfr_sgn(w->f)<=0 || sign*mpfr_sgn(w->g)<=0) return 0;
        }
        r->nearest=3;
        return 1;
    }
    return 0;
}
