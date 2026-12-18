"""Independent gap identity and 640-bit rounding-cell checks with Arb."""
import math, random
from gamma_fit import from_sample, from_summary, ball, exact, Fraction
from gamma32 import bits, value, arb, ctx, boundary, INF, solve

def check(words):
    result=from_sample(words)
    xs=list(map(exact,words))
    n=len(xs)
    m=sum(xs)/n
    with ctx.workprec(640):
        d=ball(m**n/math.prod(xs)).log()/n
        for name,(k,_) in result.items():
            for j,side in ((k-1,1),(k,-1)):
                if j<0 or j>=INF: continue
                b=Fraction(boundary(j))
                if name=='mean':
                    assert (m-b)*side>0 or (m==b and k%2==0)
                    continue
                if name=='gap':
                    assert (d-ball(b))*side>0
                    continue
                x=ball(b if name=='shape' else m/b if name=='scale' else b*m)
                assert (x.log()-x.digamma()-d)*side*(-1 if name=='scale' else 1)>0
    return result

one=bits(1)
r=check([one,bits(4)])
a=value(r['shape'][0])
assert (r['rate'][0],bits(a/2.5))==(0x3f7529a4,0x3f7529a5)
assert (r['scale'][0],bits(2.5/a))==(0x3f85a880,0x3f85a87f)
r=check([one,bits(2)])
assert r['shape'][0]==0x410a74b3
assert from_summary(r['mean'][0],r['gap'][0])['shape'][0]==0x410a74b4
for sample in [[1,INF-1],[one,one+1],[one+1,one+2],[1,2],[INF-2,INF-1],[1,1,2,3]]:
    check(sample)
rng=random.Random(742)
for _ in range(100):
    check([rng.randrange(1,INF) for _ in range(rng.randrange(2,11))])
    m,d=rng.randrange(1,INF),rng.randrange(1,INF)
    assert from_summary(m,d)['shape'][0]==solve(d)[0]
for sample in [[],[one],[one,one],[0,one],[INF,one],[0x80000000,one]]:
    try: from_sample(sample)
    except ValueError: continue
    raise AssertionError(sample)
print('108 samples, 100 summary shape comparisons, 6 invalid/constant cases passed')
