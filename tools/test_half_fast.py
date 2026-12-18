"""Check fast fits against the unfiltered MPFR build, including histogram transitions."""
from bench_mixed import load, measure, sample, struct
fast, slow = load("mixed"), load("mixed_reference")
count = 0
for m,end in [(1,0x7c00),(2,0x3c00)]:
    for src,dst in [(16,16),(16,32),(32,16),(16,64)]:
        for n in [7,33,257]:
            raw=sample(m,src,n,"ordinary")
            a,b=[measure(fn,m,src,dst,n,"ordinary",raw) for fn in (fast,slow)]
            assert (a["words"],a["mask"])==(b["words"],b["mask"])
            if dst!=64: assert a["p"]==53
            count+=1
    keys=b"".join(struct.pack("<H",k) for k in range(1,end))
    for n in [2*end-1,2*end,2*end+1]:
        raw=(keys*3)[:2*n]
        a,b=[measure(fn,m,16,32,n,"dense",raw) for fn in (fast,slow)]
        assert (a["words"],a["mask"])==(b["words"],b["mask"])
        count+=1
print(count,"MPFR comparisons passed")
