#ifndef CR_GAMMA_BOUND_H
#define CR_GAMMA_BOUND_H
typedef struct {
    mpfr_t sum,n,lo,hi,b,x,t,v,w;
} gamma_work;

/* An outward bound for G(q)-d. q is b, b*sum/n, or sum/(b*n).
   G decreases, so use the opposite direction for q. */
static void gamma_bound(gamma_work *s, unsigned kind, mpfr_rnd_t dir) {
    mpfr_rnd_t rev=dir==UP ? DOWN : UP;
    if(kind==CR_SHAPE) mpfr_set(s->x,s->b,NEAR);
    else if(kind==CR_RATE) {
        mpfr_mul(s->x,s->b,s->sum,rev);
        mpfr_div(s->x,s->x,s->n,rev);
    } else {
        mpfr_mul(s->t,s->b,s->n,dir);
        mpfr_div(s->x,s->sum,s->t,rev);
    }
    mpfr_log(s->v,s->x,dir);
    mpfr_digamma(s->w,s->x,rev);
    mpfr_sub(s->v,s->v,s->w,dir);
    mpfr_sub(s->v,s->v,dir==UP?s->lo:s->hi,dir);
}

#endif
