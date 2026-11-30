import CofactorCatalog
/-! An upper bound for the sum of the reciprocals of the divisors. -/
namespace UnitaryResearch.CofactorEuler
open Nat Finset
set_option maxHeartbeats 1200000
def factor (p : ℕ) : ℚ := p/((p:ℚ)-1)
theorem bound {k : ℕ} (kp : 0<k) :
    ∑d∈k.divisors,(1:ℚ)/d≤∏p∈k.primeFactors,factor p := by
  have kq : (0:ℚ)<k := by exact_mod_cast kp
  have eq : (∑d∈k.divisors,(1:ℚ)/d)=(∑d∈k.divisors,(d:ℚ))/k := by
    rw [←Nat.sum_div_divisors k (fun d => (d:ℚ)),sum_div]
    apply sum_congr rfl
    intro d hd
    have dp:=Nat.pos_of_mem_divisors hd
    have spec:=Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have f : ((k/d:ℕ):ℚ)*d=k := by exact_mod_cast spec
    field_simp [kq.ne',(show (d:ℚ)≠0 by positivity)]
    linarith
  have prodn:=Nat.prod_primeFactors_pow_factorization kp.ne'
  have prods:=Nat.sum_divisors kp.ne'
  have base : (k:ℚ)=∏ p∈k.primeFactors,(p:ℚ)^k.factorization p := by exact_mod_cast prodn
  have numer : (∑ d∈k.divisors,(d:ℚ))=∏p∈k.primeFactors,∑ i∈range (k.factorization p+1),(p:ℚ)^i := by
    have z:=congrArg (fun t : ℕ => (t:ℚ)) prods
    push_cast at z;exact z
  rw [eq,numer,base,←prod_div_distrib]
  apply prod_le_prod
  · intro p _;positivity
  · intro p hp
    have pp:=Nat.prime_of_mem_primeFactors hp
    have pq : (1:ℚ)<p := by exact_mod_cast pp.one_lt
    unfold factor
    apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
    rw [geom_sum_mul,pow_succ]
    linarith
theorem decreasing {a b : ℕ} (ag : 2≤a) (ab : a≤b) : factor b≤factor a := by
  have aq : (1:ℚ)<a := by exact_mod_cast (show 1<a by omega)
  have bq : (a:ℚ)≤b := by exact_mod_cast ab
  unfold factor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith
#print axioms bound
end UnitaryResearch.CofactorEuler
