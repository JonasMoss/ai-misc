"""Mixed precision timings. One thread, packed arrays prepared outside timing."""
from mixed import c,root,run,Result,FORMATS
import time,statistics,json,struct,random,sys
def load(name):
    fn=c.CDLL(str(root/'build'/(name+'.dll'))).cr_fit_mixed
    fn.argtypes=run.argtypes
    fn.restype=c.c_int
    return fn

def sample(model,src,n,kind):
    f=FORMATS[src]
    rng=random.Random(109+n)
    if kind=='unique': return b''.join(struct.pack('<H',k) for k in rng.sample(range(1,0x3c00),n))
    if kind=='adjacent':
        return b''.join(((f.bias-1<<f.fraction)+j%2).to_bytes(src//8,'little') for j in range(n))
    if kind=='repeat': return (struct.pack('<'+4*f.code,.125,.25,.5,.75)*((n+3)//4))[:n*(src//8)]
    if kind=='tiny': return b''.join(k.to_bytes(src//8,'little') for k in (1,2))
    gen=(lambda:rng.gammavariate(2.5,1.25)) if model==1 else (lambda:rng.betavariate(2,5))
    return b''.join(struct.pack('<'+f.code,gen()) for _ in range(n))

def measure(fn,model,src,dst,n,kind,raw):
    if len(raw)!=n*(src//8): raise ValueError("packed length")
    r=Result()
    args=(model,raw,n,src,dst,c.byref(r))
    def call():
        if fn(*args): raise ArithmeticError(args[:1])
    t=time.perf_counter()
    call()
    warm=time.perf_counter()-t
    reps=max(1,min(5000,round(.006/max(.000001,warm))))
    times=[]
    for i in range(3 if warm>.05 else 5):
        t=time.perf_counter_ns()
        for _ in range(reps): call()
        times.append((time.perf_counter_ns()-t)/reps)
    return dict(model=model,src=src,dst=dst,n=n,kind=kind,distinct=len(set(struct.iter_unpack('<'+FORMATS[src].code,raw))),
                median_ns=statistics.median(times),batches=times,reps=reps,words=list(r.bits),mask=r.nearest,p=r.precision)

def fixtures():
    for m in [1,2]:
        for s in (16,32,64):
            for d in (16,32,64): yield m,s,d,128,'ordinary'
        for n,k in [(8,'ordinary'),(8192,'unique'),(100000,'ordinary'),(100000,'repeat'),(1000,'adjacent')]:
            yield m,16,32,n,k
        yield m,16,16,100000,'ordinary'
        yield m,16,64,100000,'ordinary'
        yield m,64,64,2,'tiny' if m==2 else 'adjacent'

if __name__=='__main__':
    stem=sys.argv[1]
    fn=load(stem)
    rows=[]
    for args in fixtures():
        m,s,d,n,k=args
        r=measure(fn,*args,sample(m,s,n,k))
        rows.append(r)
        print(*args,round(r['median_ns']/1000,2),r['p'],flush=True)
        (root/'build'/(stem+'.json')).write_text(json.dumps(rows,indent=2))
