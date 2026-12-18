"""Paired fresh-sample timings and independent checks for the fast paths."""
from bench_beta import *
from beta import rounded,vector_api
from test_beta_c import cases,from_sample,bits,value
fn=[rounded,vector_api(),rounded_api(c.CDLL(str(root/'build/beta_mpfr.dll')))]
def test(xs,ref=True,offset=0):
    a=(c.c_float*(len(xs)+offset))(*([0]*offset+xs))
    data=c.cast(c.byref(a,offset*4),c.POINTER(c.c_float))
    out=Result()
    mask=c.c_uint()
    args=(data,len(xs),c.byref(out),c.byref(mask))
    times=[]
    words=[]
    for f in fn[:3 if ref else 2]:
        t=time.perf_counter_ns()
        code=f(*args)
        times.append(time.perf_counter_ns()-t)
        assert code==0 and mask.value==3
        words.append((bits(out.alpha),bits(out.beta)))
    assert len(set(words))==1,words
    if ref: assert words[0]==from_sample([bits(x) for x in xs]),words
    return times
for i,row in enumerate(cases):
    test(list(map(value,row)),offset=i%4)
rng=random.Random(909)
for i in range(120):
    n=[4,5,31,32,33,95,96,97,98,99,192,193][i%12]
    test([rng.betavariate(2,5) for _ in range(n)],offset=i%4)
print('198 checks passed',flush=True)
results={}
for n,count in [(10,500),(1000,300),(10000,100)]:
    elapsed=[test([rng.betavariate(2,5) for _ in range(n)],False) for _ in range(count)]
    results[n]=[dict(count=count,median_ns=statistics.median(col),mean_ns=statistics.mean(col),
                     max_ns=max(col),over_1ms=sum(t>1e6 for t in col)) for col in zip(*elapsed)]
    print(n,results[n],flush=True)
(root/'build/beta_latency.json').write_text(json.dumps(results,indent=2))
