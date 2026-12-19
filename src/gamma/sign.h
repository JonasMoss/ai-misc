/* Binary64 sign test of G(x) - d at a rounding boundary, with the error
   allowance of the filter analysis in GAMMA.md. */
static int fast_sign(unsigned kind, double b, double m, double d, double err) {
    double x=kind==CR_SHAPE ? b : (kind==CR_RATE ? b*m : m/b);
    /* Restrict to the range covered by the residual filter analysis. */
    if(!(x>=0x1p-60 && x<=0x1p200)) return 0;
    double r=residual(x,d);
    double e=err+0x1p-40*(d+1/x+(x<16));
    if(kind==CR_SCALE) r=-r;
    return r>e ? 1 : (r < -e ? -1 : 0);
}
