"""Time only the native call and ctypes dispatch, using prebuilt f32 arrays."""
import ctypes as c, random, statistics, time, json, sys
from pathlib import Path
from fit import load,Result
name=sys.argv[1]
call=load(name)
rows=[]
for kind,sizes in [('gamma',[2,10,100,1000,10000,100000,1000000]),('tight',[10,1000,10000]),('wide',[1000,10000]),('cluster',[1000,10000])]:
    for n in sizes:
        rng=random.Random(2026+n)
        if kind=='gamma': sample=[rng.gammavariate(2.5,1.25) for _ in range(n)]
        if kind=='tight': sample=[1+(i%2)*2**-23 for i in range(n)]
        if kind=='cluster': sample=[1+rng.randrange(2000)*2**-23 for _ in range(n)]
        if kind=='wide': sample=[2**rng.uniform(-145,125) for _ in range(n)]
        data=(c.c_float*n)(*sample)
        r=Result()
        def once():
            rc=call(data,n,c.byref(r))
            if rc: raise RuntimeError(rc)
        t=time.perf_counter()
        once()
        warm=time.perf_counter()-t
        iters=max(1,min(1000,round(.03/warm)))
        timings=[]
        for _ in range(3 if warm>.12 else 7):
            t=time.perf_counter_ns()
            for i in range(iters): once()
            timings.append((time.perf_counter_ns()-t)/iters)
        med=statistics.median(timings)
        rows.append(dict(sample=kind,n=n,median_ns=med,times_ns=timings,iterations=iters,output=bytes(r).hex()))
        print(kind,n,round(med/1e6,5),'ms',r.nearest,flush=True)
        Path('build/'+name+'.json').write_text(json.dumps(rows,indent=2))
