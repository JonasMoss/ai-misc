"""Binary64 output timings and differential checks on identical packed observations."""
from bench_mixed import load,measure,sample,root,json
from mixed import Result,c

def once(fn,m,src,n,raw):
    out=Result()
    if fn(m,raw,n,src,64,c.byref(out)): raise ArithmeticError(m,src,n)
    return list(out.bits),out.nearest

if __name__=="__main__":
    fast,control=load("mixed"),load("mixed_reference")
    rows=[]
    for m in (1,2):
        for src in (16,32):
            for n,kind in [(128,"ordinary"),(100000,"ordinary"),(2,"adjacent"),(8,"repeat")]:
                raw=sample(m,src,n,kind)
                row=measure(fast,m,src,64,n,kind,raw)
                assert (row["words"],row["mask"])==once(control,m,src,n,raw)
                print(m,src,n,kind,round(row["median_ns"]/1e6,4),"ms",flush=True)
                rows.append(row)
    (root/"results"/"predict64.json").write_text(json.dumps(rows,indent=2))
