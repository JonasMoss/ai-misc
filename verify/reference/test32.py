from gamma32 import *
import random,time,collections
rng=random.Random(132)
cases={1,2,3,INF-1}
for center in [SMALL,LARGE,1<<20,1<<21,1<<23,253<<23]:
    cases.update(range(center-10,center+11))
for exp in range(255):
    for m in [0,1,2**23-1,2**23-2]+[rng.randrange(2**23) for _ in range(40)]:
        cases.add((exp<<23)+m)
cases.discard(0)
start=time.perf_counter()
counts=collections.Counter()
for k in sorted(cases):
    y,p=solve(k)
    z,q=solve(k,True)
    assert y==z,(k,y,z)
    counts[p,q]+=1
    with ctx.workprec(320):
        def residual(i):
            a=arb(boundary(i))
            return a.log()-a.digamma()-arb(value(k))
        assert residual(y-1)>0 and (y==INF or residual(y)<0),k
print(len(cases),counts,time.perf_counter()-start)
print('tails',SMALL+INF-LARGE,'middle',LARGE-SMALL-1)
