import Std
namespace GammaMLE

-- For 1 <= x <= 2. Tail after 21 terms is below 10^-20.
def series (x : Rat) : Rat :=
  let z := (x-1)/(x+1)
  2*z*((List.range 21).foldr (fun i acc => 1/((2*i+1 : Nat) : Rat) + z*z*acc) (0 : Rat))

def err : Rat := 1/10^20

-- log x for x >= 1; exponent determined by binary lengths.
def logPos (x : Rat) : Rat :=
  let k := x.num.natAbs.log2 - x.den.log2
  let y := x / (2:Rat)^k
  if y < 1 then series (2*y) + ((k:Rat)-1)*series 2
  else series y + (k:Rat)*series 2

def lg (x : Rat) : Rat := if x < 1 then -logPos (1/x) else logPos x

def radius (x : Rat) : Rat :=
  ((x.num.natAbs.log2 + x.den.log2 + 2 : Nat) : Rat)*err

-- Enclose log a - digamma a by shifting to y >= 20.
def gap (a : Rat) : Rat × Rat :=
  let y := a+20
  let t := 1/(y*y)
  let h := 1/(2*y)+t*(1/12+t*(-1/120+t*(1/252+t*(-1/240+t*(1/132-t*691/32760)))))
  let r := a/y
  let v := lg r + ((List.range 20).map fun (i : Nat) => 1/(a+i)).sum + h
  (v-radius r, v+radius r+t^7/12)

def check (xs : List Rat) (lo hi rateLo rateHi tol : Rat) : Bool :=
  let m := xs.sum / xs.length
  let rs := xs.map fun x => m/x
  let d := (rs.map lg).sum / xs.length
  let e := (rs.map radius).sum / xs.length
  decide (xs ≠ [] ∧ xs.all (fun x => decide (0 < x)) = true ∧
    0 < lo ∧ lo < hi ∧ 0 < rateLo ∧ rateLo*m ≤ lo ∧ hi ≤ rateHi*m ∧
    hi-lo ≤ tol ∧ rateHi-rateLo ≤ tol ∧
    d+e < (gap lo).1 ∧ (gap hi).2 < d-e)

end GammaMLE


set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem sample_certificate :
  GammaMLE.check [(1 / 1 : Rat), (2 / 1 : Rat), (3 / 1 : Rat), (4 / 1 : Rat), (5 / 1 : Rat)] (370164381000833 / 100000000000000 : Rat) (370164381000931 / 100000000000000 : Rat) (370164381000833 / 300000000000000 : Rat) (370164381000931 / 300000000000000 : Rat) (1 / 1000000000000 : Rat) = true := by decide +kernel
