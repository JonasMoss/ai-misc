import sys,random,ctypes as c
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'reference'))
from gamma32 import bits,value
from beta_fit import from_sample
from beta import fit,run,Result
rng=random.Random(182)
cases=[[1,2],[1,0x3f7fffff],[0x3f7ffffe,0x3f7fffff],[bits(.5),bits(.5)+1],
       [bits(.125),bits(.25),bits(.5),bits(.75)], [bits(.25),bits(.75)]]
for i in range(24):
    n=[2,5,16,32][i%4]
    cases.append([bits(rng.uniform(.0001,.9999)) for _ in range(n)])
    cases.append([rng.randrange(1,0x3f800000) for _ in range(n)])
    base=rng.randrange(1,0x3f7ff000)
    cases.append([base,base+1]+[base+rng.randrange(16) for _ in range(n-2)])
def check_samples():
    for words in cases:
        actual=tuple(map(bits,fit([value(k) for k in words])))
        expected=from_sample(words)
        assert actual==expected,(words,actual,expected)

if __name__=='__main__':
    check_samples()
    xs=[.125,.25,.5,.75]
    assert fit(xs)==fit([1-x for x in xs])[::-1]==fit(xs[::-1])
    for data,status in [([],1),([0,.5],1),([1,.5],1),([float('nan'),.5],1),([.5],2),([.25,.25],2)]:
        out=Result(7,9)
        assert run((c.c_float*len(data))(*data),len(data),c.byref(out))==status
        assert (out.alpha,out.beta)==(7,9)
    print(len(cases),'Arb matches, reflection, reversal and 6 error tests passed')
