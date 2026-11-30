import CofactorTwoAdic
/-! Each of the small binary factors costs at most its odd companion
except at the possible components 3 and 11. -/
namespace UnitaryResearch.CofactorLowProduct
open Nat Finset UnitaryResearch.CofactorTwoAdic UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 1800000
theorem single {n : ℕ} {T : Finset ℕ} (sub : T⊆O n) (x : ℕ) : (T.filter (fun p => X n p=x)).card≤1 := by
  apply card_le_one.mpr
  intro p hp q hq
  exact ComponentModel.inject (sub (mem_filter.mp hp).1) (sub (mem_filter.mp hq).1) ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
theorem spike {n : ℕ} {T : Finset ℕ} (sub : T⊆O n) (x : ℕ) {c : ℚ} (cg : 1≤c) :
    (∏p∈T,if X n p=x then c else 1)≤c := by
  rw [←prod_filter,prod_const]
  simpa only [pow_one] using pow_le_pow_right₀ cg (single sub x)
theorem subset_bound {n : ℕ} {T : Finset ℕ} (lowSub : T⊆low n) : 3*(∏p∈T,2^v n p)≤16*(∏p∈T,oddShift n p) := by
  have sub : T⊆O n := lowSub.trans sdiff_subset
  let A (p : ℕ) : ℚ:=if X n p=3 then 4 else 1
  let B (p : ℕ) : ℚ:=if X n p=11 then 4/3 else 1
  have ap p : 1≤A p := by dsimp [A];split <;> norm_num
  have bp p : 1≤B p := by dsimp [B];split <;> norm_num
  have one p (hp : p∈T) : (2:ℚ)^v n p≤(A p*B p)*(oddShift n p:ℚ) := by
    obtain ⟨h,out⟩:=mem_sdiff.mp (lowSub hp)
    have vc : v n p≤2 := by by_contra! z;exact out (mem_filter.mpr ⟨h,z⟩)
    have b : 2^v n p≤4 := Nat.pow_le_pow_right (by decide) vc
    have lo:=shift_pos n p;have od:=odd_shift n p
    have eq:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
    change 2^v n p*oddShift n p=1+X n p at eq
    by_cases u : 2^v n p≤oddShift n p
    · have q : (2:ℚ)^v n p≤oddShift n p := by exact_mod_cast u
      exact q.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (ap p) (bp p)))
    · have d : oddShift n p=1 ∨ oddShift n p=3 := by omega
      have gx : 3≤X n p := (ComponentModel.component (mem_image.mpr ⟨p,h,rfl⟩)).2.2
      rcases d with d|d
      · rw [d,mul_one] at eq
        have three : X n p=3 := by omega
        have q : (2:ℚ)^v n p≤4 := by exact_mod_cast b
        simpa [A,B,three,d] using q
      · rw [d] at eq
        have el : X n p=11 := by omega
        have q : (2:ℚ)^v n p≤4 := by exact_mod_cast b
        norm_num [A,B,el,d];exact q
  have total:=prod_le_prod (fun p (_ : p∈T) => by positivity) one
  rw [prod_mul_distrib,prod_mul_distrib] at total
  have caps : (∏p∈T,A p)*(∏p∈T,B p)≤4*(4/3:ℚ) := mul_le_mul (spike sub 3 (by norm_num)) (spike sub 11 (by norm_num)) (prod_nonneg (fun p _ => (by norm_num : (0:ℚ)≤1).trans (bp p))) (by norm_num)
  have ub:=total.trans (mul_le_mul_of_nonneg_right caps (by positivity))
  have scaled : (3:ℚ)*(∏p∈T,(2:ℚ)^v n p)≤16*(∏p∈T,(oddShift n p:ℚ)) := by linarith
  exact_mod_cast scaled
theorem bound (n : ℕ) : 3*(∏p∈low n,2^v n p)≤16*(∏p∈low n,oddShift n p) := subset_bound Subset.rfl
#print axioms subset_bound
#print axioms bound
end UnitaryResearch.CofactorLowProduct
