"""Differential tests against the directed MPFR path without the fast filter."""
import random, sys, ctypes as c
from fit import load,Result
fast,slow=load('fit_avx2' if '--simd' in sys.argv else 'fit'),load('mpfr_only')
rng=random.Random(159)
total=0
def compare(xs):
    global total
    a=(c.c_float*len(xs))(*xs)
    x,y=Result(),Result()
    assert fast(a,len(a),c.byref(x))==slow(a,len(a),c.byref(y))==0
    assert bytes(x)==bytes(y), (xs,bytes(x).hex(),bytes(y).hex())
    total+=1
for i in range(250):
    n=rng.choice([2,3,31,32,33,64,65,128])
    e=rng.randrange(-123,120)
    compare([2.**e*rng.gammavariate(2.5,1) for _ in range(n)])
    compare([2.**e*(1+rng.randrange(4096)*2**-23) for _ in range(n)])
    compare([2.**rng.uniform(-148,127) for _ in range(n)])
    compare([2.**e*(1+2**-23)] + [2.**e]*(n-1))
compare([1+i*2**-23 for i in range(257)]*2)
print(total,'optimized vs MPFR-only comparisons passed')
