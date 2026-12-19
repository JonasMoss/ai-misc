"""Spot checks against Arb and single-thread batch timings."""
from exhaust import fn, root, U, dll, c, time, json, INF, solve
from gamma32 import bits, value, SMALL, LARGE
import random, statistics

fn.argtypes=[c.c_float]
fn.restype=c.c_float
rng=random.Random(42)
cases=set(rng.randrange(1,INF) for _ in range(30000))
for k in [1,1<<20,1<<21,1<<23,SMALL,LARGE,INF-1]:
    cases.update(range(max(1,k-10),min(k+11,INF)))
for k,wrong,y in json.loads((root/'results/gamma32-before.json').read_text())['mismatches']:
    cases.add(k)
    assert solve(k)[0]==y and abs(y-wrong)==1
for k in cases:
    got=bits(fn(value(k)))
    want=solve(k)[0]
    if got!=want: raise ArithmeticError((k,got,want))
print(len(cases),'Arb/reciprocal comparisons passed')
dll.batch.argtypes=[c.c_void_p,U,U,c.POINTER(U)]
dll.batch.restype=None
n=1<<18
out=(U*n)()
for start in [0x10000000,0x38000000,0x3f800000,0x50000000]:
    samples=[]
    for _ in range(7):
        t=time.perf_counter()
        dll.batch(fn,start,n,out)
        samples.append((time.perf_counter()-t)*1e9/n)
    print(hex(start),round(statistics.median(samples),2),'ns/input')
