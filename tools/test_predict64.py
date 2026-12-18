"""Check binary64 predictions and ill-conditioned fallbacks against Arb."""
from mixed import fit_words,FORMATS
from strict import nearest
import random
rng=random.Random(7744)
total=0
for src in (16,32):
    f=FORMATS[src]
    one=f.bias<<f.fraction
    half=one-(1<<f.fraction)
    for model,full in [('gamma',7),('beta',3)]:
        for span in [1,64,1<<(f.fraction-2),1<<f.fraction,half-1]:
            for n in (3,8,31,99):
                words=[half,half-1]+[rng.randint(half-span,min(one-1,half+span)) for _ in range(n-2)]
                actual,mask,_=fit_words(model,words,src,64)
                expected,_=nearest(words,model,input_bits=src,output_bits=64,max_bits=8192)
                assert actual==expected and mask==full,(model,src,words,actual,expected)
                total+=1
print(total,"binary64 Arb matches")
