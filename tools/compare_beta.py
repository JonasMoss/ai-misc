from bench_beta import root,samples,c,time,statistics,json,random
from beta import Result,rounded,vector_api
from test_beta_c import cases,bits,value,from_sample
dll=c.CDLL(str(root/'build/classical_beta.dll'))
batch=dll.batch_beta
batch.argtypes=[c.c_void_p,*rounded.argtypes,c.c_size_t]
methods={'nr':dll.nr_beta,'scalar':rounded,'avx2':vector_api()}
def run(k,data,n=1):
    out,mask=Result(),c.c_uint()
    t=time.perf_counter_ns()
    status=batch(methods[k],data,len(data),c.byref(out),c.byref(mask),n)
    elapsed=time.perf_counter_ns()-t
    if status: return None,elapsed
    if k!='nr': assert mask.value==3
    return (bits(out.alpha),bits(out.beta)),elapsed
timings=[]
for n in (2,10,100,1000,10000,100000,1000000):
    xs=samples('beta',n)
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
