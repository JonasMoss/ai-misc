import Std

namespace Cauchy

def directions (xs : List Rat) (m s : Rat) : List (Rat × Rat) :=
  xs.map fun x =>
    let d := m - x
    let b := d*d + s*s
    (2*s*d/b, (s*s-d*d)/b)

def check (xs : List Rat) (m s e : Rat) : Bool :=
  let us := directions xs m s
  let gx := (us.map Prod.fst).sum
  let gy := (us.map Prod.snd).sum
  let a := (us.map fun (x, _) => x*x).sum
  let b := (us.map fun (x, y) => x*y).sum
  let c := (us.map fun (_, y) => y*y).sum
  let det := a*c-b*b
  let bound := e*det/(2*(s+e)*xs.length)
  decide (0 < s ∧ 0 < e ∧ 0 < det ∧ gx*gx+gy*gy < bound*bound)

def classify (xs : List Rat) (x : Rat) : Nat :=
  let k := (xs.filter (· == x)).length
  if 2*k > xs.length then 1
  else if 2*k == xs.length then
    if xs.eraseDups.length == 2 then 2 else 3
  else 0
end Cauchy

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem sample_certificate :
  Cauchy.check [(-2 / 1 : Rat), (0 / 1 : Rat), (1 / 1 : Rat), (4 / 1 : Rat), (9 / 1 : Rat)] (18022858255427 / 25000000000000 : Rat) (9644805000173 / 5000000000000 : Rat) (1 / 1000000000 : Rat) = true := by decide +kernel
