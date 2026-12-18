import mle as m
from fractions import Fraction as F

tol = F("1e-9")
for data,code in [([0,0,1],1),([1,5],2),([0,0,1,2],3),([-1,0,1],0),([0,0,1,2,3],0)]:
    xs = list(map(F,data))
    result = m.fit(xs,tol)
    assert result[0] == code
    m.verify(m.certificate(xs,result,tol))
    print("passed",data)
m.verify(m.certificate(xs,(0,F(50),F(1)),tol).replace("= true :=", "= false :="))
