#include "cr_mle.h"
#include <stdint.h>

#include "gamma_math.h"

static inline float candidate(float input) {
    double d=input;
    if (d<=0x1p-51) return (float)(.5/d);
    if (d>=0x1p58) return (float)(1/d);
    double w=d*(1+1/(1+d));
    for(int i=0;i<5;i++) w=step(w,d);
    return (float)(1/w);
}

CR_API float cr_gamma_shape_f32(float d) {
    /* Near-midpoint exceptions confirmed by Arb. */
    switch ((F32){.f=d}.u) {
    case 0x284100c1: return (F32){.u=0x5629c7a1}.f;
    case 0x33d29f17: return (F32){.u=0x4a9b93e5}.f;
    case 0x3cd96d04: return (F32){.u=0x419807bd}.f;
    case 0x3d6cf33f: return (F32){.u=0x410ce78e}.f;
    case 0x5a109909: return (F32){.u=0x24e29d63}.f;
    default: return candidate(d);
    }
}
