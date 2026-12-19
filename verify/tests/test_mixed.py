"""All nine format pairs of both libraries against strict.py, and the forced
faithful answers of the tie builds against Arb signs."""
import struct
import cr
from cr import fit_words, FORMATS, NAMES as names
from strict import nearest
from fractions import Fraction
import random
rng=random.Random(763)
for f in FORMATS.values():
    assert f.midpoint(0)==f.exact(1)/2
    assert f.midpoint(f.inf-1)==(f.exact(f.inf-1)+(1<<(f.bias+1)))/2
    one=f.bias<<f.fraction
    assert f.midpoint(one)==1+Fraction(1,2<<f.fraction)
    for k in range(1, f.inf-1, max(1,f.inf//250)):
        assert f.exact(k)<f.midpoint(k)<f.exact(k+1)
total=0
for src,dst in [(16,16),(16,32),(32,16),(32,32),(16,64),(32,64),(64,16),(64,32),(64,64)]:
    f=FORMATS[src]
    one=f.bias<<f.fraction
    half=one-(1<<f.fraction)
    for model in names:
        cases=[[half,half-(1<<f.fraction)],[half,half+1],[1,one-1],
               [rng.randrange(half-(2<<f.fraction),one) for i in range(6)]]
        if model=='gamma': cases.extend([[1,f.inf-1],[1,2],[f.inf-1,f.inf-2]])
        else: cases.extend([[one-2,one-1],[1,2]])
        for words in cases:
            actual,mask,p=fit_words(model,words,src,dst)
            ref,q=nearest(words,model,input_bits=src,output_bits=dst,max_bits=8192)
            assert actual==ref and mask==(1<<len(actual))-1,(model,src,dst,words,actual,ref)
            total+=1
        for words in [[],[0,1],[1,1],[1,f.inf],[1,f.inf+1],[1,1<<(src-1)]]:
            try: fit_words(model,words,src,dst)
            except ValueError: continue
            raise AssertionError(words)
    print(src,dst,'passed',flush=True)
print(total,'matches')

# Test-only DLL suppresses decisions inside independently verified cells.
from strict import _beta,arb,ctx,ball
fallbacks=set()
for f in FORMATS.values():
    raw=struct.pack('<'+f.code*2,.25,.5)
    for g in FORMATS.values():
        for model in (1,2):
            code,r=cr.call(('gamma','beta')[model-1],raw,2,f.size,g.size,'_ties')
            assert code==0
            with ctx.workprec(320):
                L=(arb(.25).log()+arb(.5).log())/2
                M=(arb(.75).log()+arb(.5).log())/2
                d=arb(.375).log()-L
                for i in range(4-model):
                    if r.nearest&(1<<i): continue
                    fallbacks.add((model,g.size))
                    k=r.bits[i]
                    for j,side in [(k-1,1),(k+1,-1)]:
                        z=ball(g.exact(j))
                        if model==1:
                            a=[z,z*.375,arb(.375)/z][i]
                            assert (a.log()-a.digamma()-d)*side*(-1 if i==2 else 1)>0
                        else:
                            assert _beta(z,*((M,L) if i else (L,M)),320)==side
print('Forced faithful coverage',sorted(fallbacks))
assert fallbacks=={(m,f) for m in (1,2) for f in FORMATS}
