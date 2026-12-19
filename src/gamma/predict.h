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

/* Binary64 output from binary16 or binary32 data, on the 160-bit pass:
   a double-double shape prediction, checked at both exact midpoints of
   each of the three proposed cells by the directed sign test. */
static int predict_gamma(search *s,cr_result *r) {
    gamma_work *w=s->w;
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
        if(!k || k>=s->out.inf || sign(s,k-1,1)!=1 || sign(s,k,1)!=-1) return 0;
        r->bits[s->index]=k;
    }
    r->nearest=7;
    return 1;
}

