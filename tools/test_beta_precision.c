/* Exercise the maximum precision branch on symmetric data without
   waiting for a real observation to force a halfway ambiguity. */
#include "../src/beta_fit.c"
BETA_API int test_precision(void) {
    const float sample[]={.25f,.75f};
    work w;
    mpfr_inits2(4096,VARIABLES);
    statistics(&w,sample,2);
    unsigned mask=0;
    float a=0;
    int good=coordinate(&w,0,&a,&mask,4096) && mask==1 &&
        (word){.f=a}.k==(word){.f=1.9538947343826294f}.k;
    /* Manufacture a tie at the boundary above 1. Equal negative
       log means make a=b the zero of K. Enclose L=M=psi(a)-psi(2a). */
    double q=boundary(0x3f800000);
    mpfr_set_d(w.x,q,R);
    mpfr_set_d(w.y,2*q,R);
    mpfr_digamma(w.f,w.x,D);
    mpfr_digamma(w.g,w.y,U);
    mpfr_sub(w.lo[0],w.f,w.g,D);
    mpfr_digamma(w.f,w.x,U);
    mpfr_digamma(w.g,w.y,D);
    mpfr_sub(w.hi[0],w.f,w.g,U);
    mpfr_set(w.lo[1],w.lo[0],R);
    mpfr_set(w.hi[1],w.hi[0],R);
    mask=0;
    good=good && side(&w,0,q,4096)==0 &&
        coordinate(&w,0,&a,&mask,4096) && a==1 && mask==0;
    mpfr_clears(VARIABLES);
    return good;
}
