"""Scalar Newton vs the certified Beta fits: paired timings and Arb accuracy."""
import ctypes as c,json,random,statistics,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tests'))
from cr import Result,load,BUILD
from test_beta_c import cases,bits,value,from_sample
root=Path(__file__).resolve().parents[1]
dll=c.CDLL(str(BUILD/'classical_beta.dll'))
batch=dll.batch_beta
batch.argtypes=[c.c_void_p,c.c_void_p,c.c_size_t,c.POINTER(Result),c.c_size_t]
methods={'nr':dll.nr_beta_fit,'scalar':load('beta'),'avx2':load('beta','_avx2')}
def samples(n):
    rng=random.Random(192+n)
    return (c.c_float*n)(*(rng.betavariate(2,5) for _ in range(n)))
def run(k,data,n=1):
    out=Result()
    t=time.perf_counter_ns()
    status=batch(methods[k],data,len(data),c.byref(out),n)
    elapsed=time.perf_counter_ns()-t
    if status: return None,elapsed
    if k!='nr': assert out.nearest==3
    return tuple(out.bits[:2]),elapsed
timings=[]
for n in (2,10,100,1000,10000,100000,1000000):
    xs=samples(n)
    row={'n':n}
    for k in methods:
        ans,t=run(k,xs,3)
        assert ans
        row[k]=dict(words=ans,reps=max(1,min(30000,round(30000000/t))),ns=[])
    for j in range(9):
        order=list(methods)
        for k in order[j%3:]+order[:j%3]:
            count=row[k]['reps']
            ans,t=run(k,xs,count)
            assert ans==row[k]['words']
            row[k]['ns'].append(t/count)
    for k in methods: row[k]['median']=statistics.median(row[k]['ns'])
    print(n,[round(row[k]['median'],1) for k in methods],flush=True)
    timings.append(row)
rng=random.Random(909)
groups={'beta':[[bits(rng.betavariate(2,5)) for _ in range([4,10,32,100][j%4])] for j in range(120)],'stress':cases}
accuracy={}
for group,rows in groups.items():
    totals={k:dict(failed=0,wrong=0,max_steps=0) for k in methods}
    for words in rows:
        ref=from_sample(words)
        xs=(c.c_float*len(words))(*map(value,words))
        for k,result in totals.items():
            ans,_=run(k,xs)
            if not ans: result['failed']+=1
            elif ans!=ref:
                result['wrong']+=1
                result['max_steps']=max(result['max_steps'],*(abs(a-b) for a,b in zip(ans,ref)))
    print(group,totals,flush=True)
    accuracy[group]=totals
(root/'results/beta-nr.json').write_text(json.dumps(dict(timings=timings,accuracy=accuracy),indent=2))
