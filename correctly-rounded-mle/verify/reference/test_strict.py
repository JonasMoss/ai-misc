from strict import nearest
from gamma32 import bits,INF
from gamma_fit import from_sample as gamma
from beta_fit import from_sample as beta

gcases=[[bits(1),bits(4)],[1,INF-1],[1,2],[bits(1),bits(1)+1],[INF-2,INF-1]]
bcases=[[bits(t) for t in [.125,.25,.5,.75]],[bits(.25),bits(.75)],
        [bits(.5),bits(.5)+1],[1,2],[1,0x3f7fffff],[0x3f7ffffe,0x3f7fffff]]
for model,cases in [('gamma',gcases),('beta',bcases)]:
    for words in cases:
        actual,p=nearest(words,model,max_bits=2048)
        if model=='gamma':
            result=gamma(words)
            expected=tuple(result[k][0] for k in ('shape','rate','scale'))
        else:
            expected=beta(words)
        assert actual==expected,(model,words,actual,expected)
        print(model,words,p)
