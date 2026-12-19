"""Enumerate raw binary32 encodings. Audit flagged cases with Arb."""
import ctypes as c, json, time, sys, os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'reference'))
from gamma32 import solve, INF, arb, ctx, value, boundary
build=root.parent/'build'
dll=c.CDLL(str(build/'shape_harness.dll'))
fn=c.CDLL(str(build/'cr_shape.dll')).cr_gamma_shape_f32
chunk=1<<19
U=c.c_uint32
dll.filter.argtypes=[c.c_void_p,U,U,c.POINTER(U)]
dll.filter.restype=U

def scan(k):
    n=min(chunk,INF-k)
    buf=(U*(2*n))()
    count=dll.filter(fn,k,n,buf)
    return list(zip(buf[:2*count:2],buf[1:2*count:2]))

def run():
    if os.name=='nt':
        if not c.windll.kernel32.SetPriorityClass(c.c_void_p(-1),64): raise c.WinError()
    flagged=[]
    t=time.perf_counter()
    with ThreadPoolExecutor(max_workers=8) as pool:
        for i,rows in enumerate(pool.map(scan,range(1,INF,chunk))):
            flagged.extend(rows)
            if i%256==255: print((i+1)*chunk,len(flagged),flush=True)
    elapsed=time.perf_counter()-t
    print('Filter seconds',elapsed,'flagged',len(flagged),flush=True)
    bad=[]
    closest=[]
    for k,b in flagged:
        y,p=solve(k)
        if y!=b: bad.append([k,b,y])
        if 0<y<INF:
            with ctx.workprec(160):
                d=arb(value(k))
                for j in (y-1,y):
                    a=arb(boundary(j))
                    diff=a.log()-a.digamma()-d
                    if not (diff>0 if j==y-1 else diff<0): raise ArithmeticError(k)
                    closest.append([float(abs(diff)/d),k,y,j])
    result=dict(inputs=INF-1,flagged=len(flagged),mismatches=bad,
                smallest_relative_residuals=sorted(closest)[:32])
    (build/'report.json').write_text(json.dumps(result,indent=2))
    print(len(bad),bad[:5],sorted(closest)[:3])
if __name__=='__main__': run()
