"""AVX2 tails, alignment, subnormals and invalid lanes vs MPFR."""
from fit import load, Result
import ctypes as c
import random
rng=random.Random(95)
avx,ref=load('fit_avx2'),load('mpfr_only')
cases=0
for n in (3,4,5,7,8,9,15,16,17,31,32,33,95,96,97,98,99,127,128,129,191,192,193,511,1025):
    for offset in range(4):
        data=(c.c_uint32*(n+offset))()
        for j in range(n):
            data[j+offset]=rng.choice([1,0x007fffff,0x00800000,0x7f7fffff,
                                        0x3fbfffff,0x3fc00000,rng.randrange(1,0x7f800000)])
        data[offset]=1
        data[-1]=0x7f7fffff
        ptr=c.cast(c.byref(data,offset*4),c.POINTER(c.c_float))
        a,b=Result(),Result()
        assert avx(ptr,n,c.byref(a))==ref(ptr,n,c.byref(b))==0
        assert bytes(a)==bytes(b)
        for bad in (0,0x80000000,0x7f800000,0x7fc00001,0xbf800000):
            data[-1]=bad
            assert avx(ptr,n,c.byref(a))==1
        cases+=1
print(cases,'alignment/tail comparisons and',cases*5,'invalid inputs passed')
