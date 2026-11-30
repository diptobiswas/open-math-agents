import CofactorLogLoss
/-! The improved divisor demand uses the logarithm of the abundance
product and the contributions of squarefree divisors of the cofactor. -/
namespace UnitaryResearch.CofactorLogDemand
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorDivisorMass UnitaryResearch.CofactorRays
set_option maxHeartbeats 2100000
theorem fiber_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (7/4:ℚ)+(∑d∈(cof n).divisors,discount d)<∑d∈(cof n).divisors,(1:ℚ)/d := by
  let D:=(cof n).divisors
  have one : 1∈D := Nat.mem_divisors.mpr ⟨one_dvd _,(positive n).ne'⟩
  have mp p (hp : p∈O n) : oddShift n p∈D := Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (oddShift n) hp,(positive n).ne'⟩
  have h : (2/3:ℚ)<∑d∈D,fiber d := by
    apply (CofactorLogLoss.lower hn no3).trans_le
    rw [←sum_fiberwise_of_maps_to mp]
    exact sum_le_sum (fun d hd => ray hn no3 (Nat.pos_of_mem_divisors hd))
  rw [←add_sum_erase _ _ one,show fiber 1=1/6 by norm_num [fiber,start]] at h
  have bound:=sum_le_sum (s:=D.erase 1) (f:=fun d => (3/2:ℚ)*fiber d+discount d) (g:=fun d => (1:ℚ)/d) (fun d hd => by
    have ne:=ne_of_mem_erase hd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)) (positive n)
    unfold fiber start discount
    rw [if_neg ne]
    split <;> split <;> (try omega) <;> norm_num <;> field_simp <;> linarith)
  rw [sum_add_distrib,←mul_sum] at bound
  change _+ (∑ d∈D,discount d)<∑ d∈D,(1:ℚ)/d
  rw [←add_sum_erase _ discount one,←add_sum_erase D (fun d => (1:ℚ)/d) one,show discount 1=0 by decide +kernel,zero_add]
  simp only [Nat.cast_one,div_one]

  linarith only [h,bound]
def squareDiscount (B : Finset ℕ) : ℚ:=∑ C∈B.powerset,discount (∏p∈C,p)
theorem square_bound {k : ℕ} (kp : 0<k) {B : Finset ℕ} (inc : B⊆k.primeFactors) :
    squareDiscount B≤∑d∈k.divisors,discount d := by
  let f (C : Finset ℕ):=∏p∈C,p
  have sub {C : Finset ℕ} (h : C∈B.powerset) := (mem_powerset.mp h).trans inc
  have prime {C : Finset ℕ} (h : C∈B.powerset) : (f C).primeFactors=C :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (sub h hp))
  have inj : Set.InjOn f (B.powerset:Set (Finset ℕ)) := by
    intro C hC D hD eq;rw [←prime hC,eq,prime hD]
  have inside : B.powerset.image f⊆k.divisors := by
    intro z hz;obtain ⟨C,hC,rfl⟩:=mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset C k.primeFactors id (sub hC)).trans (Nat.prod_primeFactors_dvd k),kp.ne'⟩
  unfold squareDiscount
  change ∑C∈B.powerset,discount (f C)≤_
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg inside (fun d _ _ => by unfold discount;split <;> positivity)
#print axioms fiber_bound
#print axioms square_bound
end UnitaryResearch.CofactorLogDemand
