/* One coordinate at a time. Swap the two mean logs to solve for beta.
   K = F-H is increasing in y. At K=0 the common score decreases in x.
   Every return of a nonzero sign is backed by directed score bounds. */
static int side(work *w,int swap,double threshold,mpfr_prec_t p) {
    mpfr_set_d(w->a,threshold,R);
    mpfr_digamma(w->A,w->a,D);
    mpfr_digamma(w->B,w->a,U);
    mpfr_set_ui_2exp(w->l,1,-152,R);
    mpfr_set_ui_2exp(w->h,1,282,R);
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

static int neighbors(work *w,int swap,uint32_t j,mpfr_prec_t p) {
    return (!j || side(w,swap,(word){.k=j}.f,p)==1) &&
           (j+1==INF || side(w,swap,(word){.k=j+1}.f,p)==-1);
}

static int coordinate(work *w,int swap,float *out,unsigned *mask,mpfr_prec_t p) {
    uint32_t l=0,h=INF;
    while(l<h) {
        uint32_t j=l+(h-l)/2;
        int c=side(w,swap,boundary(j),p);
#ifdef CR_TEST_BETA_TIE
        /* Suppress a decision only if the actual neighbors already bracket. */
        if(h-l<=2 && neighbors(w,swap,j,p)) c=0;
#endif
        if(c>0) l=j+1;
        else if(c<0) h=j;
        else {
#ifndef CR_TEST_BETA_TIE
            if(p<4096) return 0;
#endif
            if(!neighbors(w,swap,j,p)) return 0;
            *out=(word){.k=j+(j&1)}.f;
            return 1;
        }
    }
    *out=(word){.k=l}.f;
    *mask|=1u<<swap;
    return 1;
}

static int fallback(const float *data,size_t n,cr_beta_result *r,unsigned *nearest) {
    const mpfr_prec_t precisions[]={160,512,4096};
    for(unsigned i=0;i<3;i++) {
        work w;
        mpfr_prec_t p=precisions[i];
        mpfr_inits2(p,VARIABLES);
        statistics(&w,data,n);
        *nearest=0;
        int ok=coordinate(&w,0,&r->alpha,nearest,p)
            && coordinate(&w,1,&r->beta,nearest,p);
        mpfr_clears(VARIABLES);
        if(ok) return BETA_OK;
    }
    return BETA_UNRESOLVED; /* Defensive invariant check. */
}
