from gamma_mle import F, fit, verify, certificate
for values in ["1 2 3 4 5","3 3 3","0.001 0.1 0.7","1 1 1 1 10000","10 11 12"]:
    xs = list(map(F,values.split()))
    result = fit(xs,10)
    verify(certificate(xs,result))
    print("passed",values)
xs = list(map(F,[1,2,3,4,5]))
wrong = (F(3), F(3)+F("1e-11"), F(1), F(1)+F("1e-11"), F("1e-10"))
verify(certificate(xs,wrong).replace(' = true := by decide',' = false := by decide'))
print("Confirmed rejection of incorrect bracket")
for x in [0,-1]:
    try:
        fit([x,1],10)
    except ValueError:
        continue
    raise AssertionError("Invalid observation accepted")
