from beta32 import solve_beta
assert solve_beta(1,1) == (1,1)
assert solve_beta(1.5,.5) == (1,2)
assert solve_beta(.5,1.5) == (2,1)
valid = outside = 0
for i in range(1,33):
    for j in range(1,33):
        try:
            solve_beta(i/8,j/8)
            valid += 1
        except ValueError as exc:
            if "Outside the open mean domain" not in str(exc):
                raise
            outside += 1
assert (valid,outside) == (947,77)
print(valid, "certified pairs,",outside,"outside domain")
