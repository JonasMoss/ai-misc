"""Compare packed half inputs with exact widening done before AVX2 timing."""
import fit,beta,statistics,time,struct
from bench_mixed import c,measure,load,sample
for m,fn in [(1,fit.load("fit_avx2")),(2,beta.vector_api())]:
    n=100000
    raw=sample(m,16,n,"ordinary")
    xs=(c.c_float*n)(*(x for x, in struct.iter_unpack("<e",raw)))
    ref=measure(load("mixed"),m,16,32,n,"ordinary",raw)
    r=fit.Result() if m==1 else beta.Result()
    mask=c.c_uint()
    args=(xs,n,c.byref(r)) + (() if m==1 else (c.byref(mask),))
    def call():
        if fn(*args): raise ArithmeticError(m)
    call()
    times=[]
    for _ in range(5):
        t=time.perf_counter_ns()
        for i in range(20): call()
        times.append((time.perf_counter_ns()-t)/20)
    assert bytes(r)[:12 if m==1 else 8]==struct.pack("<III",*ref["words"])[:12 if m==1 else 8]
    assert (r.nearest if m==1 else mask.value)==ref["mask"]
    print(m,"median microseconds, mixed and AVX2",ref["median_ns"]/1000,statistics.median(times)/1000)
