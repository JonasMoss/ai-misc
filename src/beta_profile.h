static int side(work *w,int swap,double threshold,mpfr_prec_t p) {
    mpfr_set_d(w->a,threshold,R);
    return beta_side_at(w,swap,p,-152,282);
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
