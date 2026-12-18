"""Apply the native estimator to binary32 observations."""
import ctypes as c
from pathlib import Path

class Result(c.Structure):
    _fields_=[('alpha',c.c_float),('beta',c.c_float)]

dll=c.CDLL(str(Path(__file__).resolve().parents[1]/'build/beta.dll'))
run=dll.cr_beta_fit_f32
run.argtypes=[c.POINTER(c.c_float),c.c_size_t,c.POINTER(Result)]
run.restype=c.c_int

def fit(xs):
    data=(c.c_float*len(xs))(*xs)
    out=Result()
    status=run(data,len(xs),c.byref(out))
    if status==1: raise ValueError('expected binary32 observations strictly between 0 and 1')
    if status==2: raise ValueError('constant sample has no finite Beta MLE')
    if status: raise ArithmeticError('unresolved Beta rounding cells')
    return out.alpha,out.beta

if __name__=='__main__':
    import sys
    a,b=fit(list(map(float,sys.argv[1:])) or [.125,.25,.5,.75])
    print(f'alpha {a:.9g}\nbeta  {b:.9g}')
