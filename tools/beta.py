"""Apply the native estimator to binary32 observations."""
import ctypes as c
from pathlib import Path

class Result(c.Structure):
    _fields_=[('alpha',c.c_float),('beta',c.c_float)]

dll=c.CDLL(str(Path(__file__).resolve().parents[1]/'build/beta.dll'))
run=dll.cr_beta_fit_f32
run.argtypes=[c.POINTER(c.c_float),c.c_size_t,c.POINTER(Result)]
run.restype=c.c_int

def rounded_api(lib):
    fn=lib.cr_beta_fit_round_f32
    fn.argtypes=run.argtypes+[c.POINTER(c.c_uint)]
    fn.restype=c.c_int
    return fn

rounded=rounded_api(dll)

def fit_rounded(xs):
    data=(c.c_float*len(xs))(*xs)
    out=Result()
    mask=c.c_uint()
    status=rounded(data,len(xs),c.byref(out),c.byref(mask))
    if status==1: raise ValueError('expected binary32 observations strictly between 0 and 1')
    if status==2: raise ValueError('constant sample has no finite Beta MLE')
    if status: raise ArithmeticError('unresolved Beta rounding cells')
    return out.alpha,out.beta,mask.value

def fit(xs):
    a,b,mask=fit_rounded(xs)
    if mask!=3: raise ArithmeticError('only faithful rounding established')
    return a,b

if __name__=='__main__':
    import sys
    a,b,mask=fit_rounded(list(map(float,sys.argv[1:])) or [.125,.25,.5,.75])
    for bit,name,v in [(1,'alpha',a),(2,'beta',b)]:
        print(name,format(v,'.9g'),'nearest' if mask&bit else 'faithful')
