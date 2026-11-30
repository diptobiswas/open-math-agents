import CofactorBits
/-! The binary exponent and the bit length of n are at most quadratic in
the bit length of the odd cofactor. -/
namespace UnitaryResearch.CofactorQuadratic
open Nat Finset UnitaryResearch.CofactorBalance UnitaryResearch.ComponentModel UnitaryResearch.CofactorRemainder
set_option maxHeartbeats 2000000
theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2≤56*(Nat.log 2 (cof n)+3)^2 := by
  let t:=(O n).card
  let K:=bitBudget (cof n)
  have c : t≤2+2*K := CofactorBits.count hn
  have d : n.factorization 2≤4*t*(2+K)+4*(2*t+1)*(t+K) := CofactorBits.digits hn
  calc
    _≤4*t*(2+K)+4*(2*t+1)*(t+K) := d
    _≤4*(2+2*K)*(2+K)+4*(2*(2+2*K)+1)*(2+2*K+K) := by gcongr
    _≤56*(K+2)^2 := by nlinarith only [Nat.zero_le K]
    _=_ := rfl
theorem value {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n≤2^(112*(Nat.log 2 (cof n)+3)^2+Nat.log 2 (cof n)+2) := by
  let a:=n.factorization 2
  let k:=cof n
  let H:=56*(Nat.log 2 k+3)^2
  have cap : a≤H := binary hn
  have eq:=Nat.prod_primeFactors_pow_factorization hn.2.ne'
  change n=∏p∈n.primeFactors,X n p at eq
  rw [←mul_prod_erase _ (X n) (two hn)] at eq
  change n=2^a*(∏p∈O n,X n p) at eq
  rw [decomposition hn] at eq
  have large : 2^a+1≤2^(a+1) := by rw [pow_succ];have :=Nat.one_le_two_pow (n:=a);omega
  have inc : n≤2^a*(2^(a+1)*2^(bitBudget k)) := eq ▸ Nat.mul_le_mul_left _ (Nat.mul_le_mul large (bitBound k))
  rw [←pow_add,←pow_add] at inc
  apply inc.trans (Nat.pow_le_pow_right (by decide) _)
  change a+(a+1+bitBudget k)≤112*(Nat.log 2 k+3)^2+Nat.log 2 k+2
  change a≤56*(Nat.log 2 k+3)^2 at cap
  unfold bitBudget
  omega
#print axioms binary
#print axioms value
end UnitaryResearch.CofactorQuadratic
