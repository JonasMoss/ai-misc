"""Paired timing runs and independent Arb accuracy checks."""
from fit import Result,load
from pathlib import Path
import ctypes as c,random,sys,time,statistics,json
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'reference'))
from gamma_fit import from_sample
from gamma32 import bits
dll=c.CDLL(str(root/'build/classical.dll'))
batch=dll.repeat_fit
batch.argtypes=[c.c_void_p,c.POINTER(c.c_float),c.c_size_t,c.POINTER(Result),c.c_size_t]
functions={'nr':dll.nr_gamma_fit_f32,'stable':dll.stable_gamma_fit_f32,'cert':load()}
simd='--simd' in sys.argv
if simd:
    functions['avx2']=load('fit_avx2')
params=['shape','rate','scale']
def call(key,x,n=1):
    r=Result()
    if batch(functions[key],x,len(x),c.byref(r),n): return None
    if key in ('cert','avx2') and r.nearest!=7: raise ArithmeticError('faithful only')
    return [bits(getattr(r,k)) for k in params]

def data(xs): return (c.c_float*len(xs))(*xs)
timings=[]
for n in [2,10,100,1000,10000,100000,1000000]:
    rng=random.Random(2026+n)
    x=data([rng.gammavariate(2.5,1.25) for _ in range(n)])
    row={'n':n}
    for k in functions:
        start=time.perf_counter()
        result=call(k,x,3)
        count=max(1,min(100000,round(.06/(time.perf_counter()-start))))
        assert result is not None
        row[k]=dict(words=result,count=count,ns=[])
    for i in range(12 if simd else 9):
        order=list(functions)
        for k in order[i%len(order):]+order[:i%len(order)]:
            count=row[k]['count']
            start=time.perf_counter_ns()
            result=call(k,x,count)
            row[k]['ns'].append((time.perf_counter_ns()-start)/count)
            assert result==row[k]['words']
    for k in functions: row[k]['median']=statistics.median(row[k]['ns'])
    timings.append(row)
    print(n,{k:round(row[k]['median'],2) for k in functions},flush=True)
    if simd: assert row['avx2']['words']==row['cert']['words']

rng=random.Random(672)
accuracy={}
for group in ['gamma','wide','tight','adjacent']:
    totals={k:dict(failures=0,wrong=[0]*3,maximum=[0]*3,any_wrong=0,example=None) for k in functions}
    for i in range(200):
        n=[2,5,10,32,100][i%5]
        if group=='gamma': xs=[rng.gammavariate([.5,2.5,10,100][i%4],1.25) for _ in range(n)]
        if group=='wide': xs=[2**rng.uniform(-120,120) for _ in range(n)]
        if group=='tight': xs=[1+rng.randrange(2000)*2**-23 for _ in range(n)]
        if group=='adjacent':
            base=rng.randrange(1<<23,0x7f7ffffe)
            from gamma32 import value
            xs=[value(base+(j%2)) for j in range(n)]
        x=data(xs)
        words=list(map(bits,x))
        ref=from_sample(words)
        truth=[ref[k][0] for k in params]
        for k,t in totals.items():
            got=call(k,x)
            if got is None:
                t['failures']+=1
                continue
            if got!=truth:
                t['any_wrong']+=1
                if not t['example']: t['example']=dict(inputs=words,got=got,expected=truth)
            for j,(a,b) in enumerate(zip(got,truth)):
                t['wrong'][j]+=int(a!=b)
                t['maximum'][j]=max(t['maximum'][j],abs(a-b))
    accuracy[group]=totals
    print(group,[(k,t['failures'],t['any_wrong'],t['wrong'],t['maximum']) for k,t in totals.items()],flush=True)
(root/'results'/('simd.json' if simd else 'classical.json')).write_text(json.dumps(dict(timings=timings,accuracy=accuracy),indent=2))
