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

/* Binary64 output from binary16 or binary32 data, on the 160-bit pass:
   Newton proposes, one directed refinement corrects, and the rectangle
   certificate of BETA.md is checked with MPFR at the two corners. */
static int predict_beta(search *s,cr_result *r) {
    beta_work *w=s->w;
    beta_stats z=beta_reduce(s->data,s->n,s->in);
    double m=z.sum/s->n,q=z.second/s->n;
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
                if(!word || word>=s->out.inf) return 0;
                unpack_guess(point[j],g[j],w->t);
                mpfr_div_2ui(w->t,point[j],74,R);
                if(side) mpfr_add(point[j],point[j],w->t,R);
                else mpfr_sub(point[j],point[j],w->t,R);
                decode(w->t,word-1+side,s->out,1);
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
