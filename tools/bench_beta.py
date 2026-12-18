"""Single-thread raw binary32 Beta fits. Use one or more DLL stems."""
import ctypes as c, random, time, sys, statistics, json
from pathlib import Path
from beta import Result,rounded_api
root=Path(__file__).resolve().parents[1]
def samples(kind,n):
    rng=random.Random(192+n)
    if kind=='beta': xs=[rng.betavariate(2,5) for _ in range(n)]
    elif kind=='tight': xs=[.5+(i%2)*2**-24 for i in range(n)]
    elif kind=='skew': xs=[2**rng.uniform(-145,-1) for _ in range(n)]
    return (c.c_float*n)(*xs)
def test(name):
    fn=rounded_api(c.CDLL(str(root/'build'/(name+'.dll'))))
    rows=[]
    for kind,sizes in [('beta',[2,10,100,1000,10000,100000,1000000]),('tight',[10,1000]),('skew',[1000])]:
        for n in sizes:
            xs=samples(kind,n)
            r=Result()
            mask=c.c_uint()
            args=(xs,n,c.byref(r),c.byref(mask))
            def once():
                if fn(*args): raise ArithmeticError((kind,n))
            t=time.perf_counter()
            once()
            warm=time.perf_counter()-t
            reps=max(1,min(10000,round(.012/warm)))
            timings=[]
            for _ in range(3 if warm>.08 else 7):
                t=time.perf_counter_ns()
                for i in range(reps): once()
                timings.append((time.perf_counter_ns()-t)/reps)
            med=statistics.median(timings)
            rows.append(dict(kind=kind,n=n,median_ns=med,times_ns=timings,reps=reps,output=bytes(r).hex(),mask=mask.value))
            print(name,kind,n,round(med/1000,3),'us',mask.value,flush=True)
            (root/'build'/(name+'.json')).write_text(json.dumps(rows,indent=2))
if __name__=='__main__':
    for name in sys.argv[1:] or ['beta']: test(name)
