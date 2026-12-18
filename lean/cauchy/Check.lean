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
