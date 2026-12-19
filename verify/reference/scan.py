"""Scan a half-open input bit range, recording failures without skipping them."""
from gamma32 import *
from collections import Counter
import time,json
start=int(sys.argv[1],0)
stop=int(sys.argv[2],0)
if not SMALL<start<stop<=LARGE: raise ValueError('Use middle range')
counts=Counter()
t=time.perf_counter()
with open(f'scan-{start:08x}-{stop:08x}.jsonl','x') as out:
    for k in range(start,stop):
        try:
            y,p=solve(k)
            counts[p]+=1
            if p>128:
                print(json.dumps(dict(input=k,output=y,precision=p)),file=out,flush=True)
        except ArithmeticError:
            counts['unresolved']+=1
            print(json.dumps(dict(input=k,error='unresolved')),file=out,flush=True)
    report=dict(start=start,stop=stop,counts=dict(counts),seconds=time.perf_counter()-t)
    print(json.dumps(report),file=out)
    print(report)
