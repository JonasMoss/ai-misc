#ifndef CR_BETA_SIDE_H
#define CR_BETA_SIDE_H
typedef struct {
    mpfr_t a,b,lo[2],hi[2],x,y,z,t,s,A,B,C,det,f,g,da,db,l,m,h,k,N,S1,S2;
} beta_work;

#define BETA_VARIABLES w.a,w.b,w.lo[0],w.lo[1],w.hi[0],w.hi[1],w.x,w.y,w.z,w.t,w.s,w.A,w.B,w.C,w.det,w.f,w.g,w.da,w.db,w.l,w.m,w.h,w.k,w.N,w.S1,w.S2,(mpfr_ptr)0
/* One coordinate at a time. Swap the two mean logs to solve for beta.
   K = F-H is increasing in y. At K=0 the common score decreases in x.
   Every return of a nonzero sign is backed by directed score bounds. */
static int beta_side_at(beta_work *w,int swap,mpfr_prec_t p,int emin,int emax) {
    mpfr_digamma(w->A,w->a,D);
    mpfr_digamma(w->B,w->a,U);
    mpfr_set_ui_2exp(w->l,1,emin,R);
    mpfr_set_ui_2exp(w->h,1,emax,R);
    mpfr_set(w->b,w->a,R);
    for(int it=0;it<p+8;it++) {
        /* Lower/upper bounds on psi(b) and psi(a+b). */
        mpfr_digamma(w->x,w->b,D);
        mpfr_digamma(w->y,w->b,U);
        mpfr_add(w->s,w->a,w->b,D);
        mpfr_digamma(w->m,w->s,D);
        mpfr_add(w->s,w->a,w->b,U);
        mpfr_digamma(w->k,w->s,U);
        /* Save the score intervals as [f,da], [g,db]. */
        mpfr_sub(w->f,w->m,w->B,D);
        mpfr_add(w->f,w->f,w->lo[swap],D);
        mpfr_sub(w->da,w->k,w->A,U);
        mpfr_add(w->da,w->da,w->hi[swap],U);
        mpfr_sub(w->g,w->m,w->y,D);
        mpfr_add(w->g,w->g,w->lo[1-swap],D);
        mpfr_sub(w->db,w->k,w->x,U);
        mpfr_add(w->db,w->db,w->hi[1-swap],U);
        if(mpfr_sgn(w->f)>0 && mpfr_sgn(w->g)>0) return 1;
        if(mpfr_sgn(w->da)<0 && mpfr_sgn(w->db)<0) return -1;
        if(mpfr_less_p(w->da,w->g)) mpfr_set(w->l,w->b,R);
        else if(mpfr_greater_p(w->f,w->db)) mpfr_set(w->h,w->b,R);
        else return 0;
        /* First bisect the exponent range, then the significand. */
        mpfr_exp_t el=mpfr_get_exp(w->l), eh=mpfr_get_exp(w->h);
        if(eh-el>1) mpfr_set_ui_2exp(w->b,1,el+(eh-el)/2-1,R);
        else {
            mpfr_add(w->b,w->l,w->h,R);
            mpfr_div_2ui(w->b,w->b,1,R);
        }
        if(mpfr_equal_p(w->b,w->l) || mpfr_equal_p(w->b,w->h)) break;
    }
    return 0;
}

#endif
