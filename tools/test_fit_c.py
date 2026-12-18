import sys, random, ctypes as c
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'reference'))
from gamma_fit import from_sample, exact, ball
from gamma32 import INF, bits, value, ctx, arb
from fit import fit, load, Result

forced=load('forced')
names=('shape','rate','scale')
def check(words,force=False):
    xs=list(map(value,words))
    expected=from_sample(words)
    res=fit(xs)
    assert res.nearest==7
    assert [bits(getattr(res,k)) for k in names]==[expected[k][0] for k in names],words
    if not force: return
    r=Result()
    assert forced((c.c_float*len(xs))(*xs),len(xs),c.byref(r))==0
    assert r.nearest==0
    with ctx.workprec(640):
        m=ball(sum(map(exact,words))/len(xs))
        d=m.log()-sum(arb(x).log() for x in xs)/len(xs)
        for name in names:
            k=bits(getattr(r,name))
            assert k%2==0
            # Strictly inside the two floats surrounding the returned one.
            for j,side in ((k-1,1),(k+1,-1)):
                if not 0<j<INF: continue
                b=arb(value(j))
                a=b if name=='shape' else b*m if name=='rate' else m/b
                assert side*(-1 if name=='scale' else 1)*(a.log()-a.digamma()-d)>0

one=bits(1)
cases=[[one,bits(4)],[one,bits(2)],[one,one+1],[1,2],[1,INF-1],
       [INF-1,INF-2],[one]*255+[one+1],[1,1,2,3],[1,2,3,4,5]]
for words in cases: check(words,True)
rng=random.Random(875)
for i in range(150):
    words=[rng.randrange(1,INF) for _ in range(rng.randrange(2,15))]
    check(words)
for data in [[],[0,1],[-1,2],[1,1],[float('inf'),1],[1,float('nan')]]:
    try: fit(data)
    except ValueError: continue
    raise AssertionError(data)
print('159 comparisons, 9 forced fallback samples, 6 invalid cases passed')
