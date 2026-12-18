"""Check the profile search separately, including suppressed midpoint tests."""
from pathlib import Path
from collections import Counter
import ctypes as c
from beta import Result,rounded_api
from test_beta_c import cases,from_sample,bits,value
from gamma32 import INF,ctx,arb
root=Path(__file__).resolve().parents[1]

def verify(mode, samples):
    lib=c.CDLL(str(root/'build'/(mode+'.dll')))
    run=rounded_api(lib)
    masks=Counter()
    for words in samples:
        data=(c.c_float*len(words))(*(value(k) for k in words))
        out=Result()
        mask=c.c_uint(99)
        status=run(data,len(data),c.byref(out),c.byref(mask))
        assert status==0 and mask.value<=3,(words,status)
        expected,box=from_sample(words,box=True)
        masks[mask.value]+=1
        for i,k in enumerate(map(bits,(out.alpha,out.beta))):
            if mask.value & (1<<i):
                assert k==expected[i],(words,k,expected[i])
            else:
                # A distance of one float from RN alone is insufficient.
                # The whole Arb box must be between the strict neighbors.
                l,h=box[i]
                with ctx.workprec(640):
                    assert k<=INF and (not k or l>arb(value(k-1)))
                    assert k+1>=INF or h<arb(value(k+1))
    print(mode,dict(masks),flush=True)
    return masks

if __name__=='__main__':
    assert verify('beta_profile',cases)=={3:len(cases)}
    m=verify('beta_tie',cases[:12])
    assert m[0] and m[1]+m[2]
    assert c.CDLL(str(root/'build/beta_precision.dll')).test_precision()==1
    print('4096-bit sample and synthetic exact tie passed')
