"""One timed native call per fresh Gamma sample. Include slow calls."""
from fit import load,Result
import time, random, ctypes as c, statistics,json
from pathlib import Path
fn=load('fit')
rows=[]
for n,num in [(10,5000),(1000,2000),(10000,500)]:
    rng=random.Random(501+n)
    times=[]
    r=Result()
    for j in range(num):
        data=(c.c_float*n)(*(rng.gammavariate(2.5,1.25) for _ in range(n)))
        start=time.perf_counter_ns()
        status=fn(data,n,c.byref(r))
        times.append(time.perf_counter_ns()-start)
        if status or r.nearest!=7: raise RuntimeError(status,r.nearest)
    times.sort()
    rows.append(dict(n=n,samples=num,median_ns=statistics.median(times),
                     mean_ns=statistics.mean(times),p99_ns=times[int(.99*num)-1],
                     max_ns=max(times),over_500us=sum(t>500000 for t in times)))
    print(rows[-1],flush=True)
Path('results/fit-latency.json').write_text(json.dumps(rows,indent=2))
