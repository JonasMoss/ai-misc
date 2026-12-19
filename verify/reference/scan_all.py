from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
from collections import Counter
import ctypes,os,time,json,msvcrt
from gamma32 import SMALL,LARGE,solve
root=Path(__file__).resolve().parent
folder=root/'checkpoints'
control=root/'workers.txt'

def low():
    api=ctypes.windll.kernel32
    if not api.SetPriorityClass(ctypes.c_void_p(-1),64): raise ctypes.WinError()

def run(pair):
    a,b=pair
    hist=Counter()
    hard=[]
    for k in range(a,b):
        try:
            y,p=solve(k)
            hist[str(p)]+=1
            if p>128: hard.append([k,y,p])
        except ArithmeticError:
            hist['unresolved']+=1
            hard.append([k,None,None])
    return dict(start=a,stop=b,counts=dict(hist),hard=hard)

def save(path,data):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data))
    tmp.replace(path)

def main():
    low()
    folder.mkdir(exist_ok=True)
    if not control.exists(): control.write_text("4")
    lock=(folder/'lock').open('a+b')
    msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
    first=json.loads((root/'scan-3f800000-3f900000.jsonl').read_text())
    assert (first['start'],first['stop'],first['counts'])==(0x3f800000,0x3f900000,{'80':1048576})
    hist=Counter(first['counts'])
    todo=[]
    size=65536
    for lo,hi in [(SMALL+1,first['start']),(first['stop'],LARGE)]:
        for a in range(lo,hi,size):
            b=min(a+size,hi)
            path=folder/f'{a:08x}.json'
            if path.exists():
                data=json.loads(path.read_text())
                assert (data['start'],data['stop'],sum(data['counts'].values()))==(a,b,b-a)
                hist.update(data['counts'])
            else: todo.append((a,b))
    total=LARGE-SMALL-1
    assert hist.total()+sum(b-a for a,b in todo)==total
    import random
    random.Random(32).shuffle(todo)
    active=set()
    base=hist.total()
    started=time.monotonic()
    with ProcessPoolExecutor(max_workers=8,initializer=low) as pool:
        while True:
            try: n=max(0,min(8,int(control.read_text(encoding='utf-8-sig'))))
            except (OSError,ValueError): n=0
            while todo and len(active)<n: active.add(pool.submit(run,todo.pop()))
            rate=(hist.total()-base)/max(.1,time.monotonic()-started)
            left=total-hist.total()
            save(root/'status.json',dict(state='complete' if not left else 'running' if active else 'paused',
                updated=time.strftime('%Y-%m-%d %H:%M:%S'),pid=os.getpid(),workers=len(active),checked=hist.total(),
                total=total,counts=dict(hist),per_second=round(rate),eta_minutes=round(left/rate/60,1) if rate and active else None))
            if not left: break
            if not active:
                time.sleep(2)
                started=time.monotonic()
                base=hist.total()
                continue
            done,active=wait(active,timeout=2,return_when=FIRST_COMPLETED)
            for f in done:
                data=f.result()
                save(folder/f"{data['start']:08x}.json",data)
                hist.update(data['counts'])

if __name__=='__main__': main()


