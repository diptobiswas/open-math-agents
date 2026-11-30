import CofactorTwoAdic
import CofactorDivisorMass
/-! A binary shift exceeds its base p only at a Mersenne prime;
the product of these small excesses is bounded by a geometric series. -/
namespace UnitaryResearch.CofactorHighProduct
open Nat Finset UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 1900000
theorem bound (n : ℕ) : 3*(∏p∈high n,2^v n p)≤4*(∏p∈high n,p) := by
  let H:=high n
  let B:=H.filter (fun p => p+1=2^v n p)
  let j (p : ℕ):=v n p-3
  let w (p : ℕ) : ℚ:=if p∈B then 1/(2:ℚ)^v n p else 0
  have hv p (hp : p∈B) : v n p=j p+3 := by have lo:=(mem_filter.mp (mem_filter.mp hp).1).2;dsimp [j];omega
  have inj : Set.InjOn j (B:Set ℕ) := by
    intro p hp q hq eq
    have ep:=(mem_filter.mp hp).2;have eq':=(mem_filter.mp hq).2
    rw [hv p hp,eq,←hv q hq,←eq'] at ep;omega
  have series (m : ℕ) : ∑i∈range m,(1/2:ℚ)^i=2-2*(1/2:ℚ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ,ih,pow_succ];ring
  have weights : (∑p∈H,w p)≤1/4 := by
    have toB : (∑p∈B,w p)=∑p∈H,w p := sum_subset (filter_subset ..) (fun p _ out => by simp [w,out])
    rw [←toB]
    have val p (hp : p∈B) : w p=(1/8:ℚ)*(1/2:ℚ)^(j p) := by
      simp only [w,if_pos hp,hv p hp,pow_add,div_pow,one_pow]
      ring
    rw [sum_congr rfl val,←mul_sum,←sum_image inj]
    have inc : B.image j⊆range (B.sup j+1) := by intro r hr;obtain ⟨p,hp,rfl⟩:=mem_image.mp hr;exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))
    have ub:=sum_le_sum_of_subset_of_nonneg (f:=fun i => (1/2:ℚ)^i) inc (fun _ _ _ => by positivity)
    rw [series] at ub
    linarith [pow_nonneg (by norm_num : (0:ℚ)≤1/2) (B.sup j+1)]
  have wlo p : 0≤w p := by dsimp [w];split <;> positivity
  have wb p : w p≤1 := by
    dsimp [w]
    split
    · apply (div_le_one (by positivity)).mpr;exact one_le_pow₀ (by norm_num)
    · norm_num
  have comp:=CofactorDivisorMass.complement H w (fun p _ => ⟨wlo p,wb p⟩)
  have high : (3/4:ℚ)≤∏p∈H,(1-w p) := by linarith
  have per p (hp : p∈H) : (1-w p)*(2:ℚ)^v n p≤p := by
    by_cases m : p∈B
    · have eq : (p:ℚ)+1=(2:ℚ)^v n p := by exact_mod_cast (mem_filter.mp m).2
      rw [show w p=1/(2:ℚ)^v n p by simp [w,m],←eq]
      field_simp
      linarith
    · have no : p+1≠2^v n p := fun e => m (mem_filter.mpr ⟨hp,e⟩)
      have cap:=cost hp
      rw [show w p=0 by simp [w,m],sub_zero,one_mul]
      exact_mod_cast (show 2^v n p≤p by omega)
  have res:=prod_le_prod (fun p (_ : p∈H) => mul_nonneg (sub_nonneg.mpr (wb p)) (by positivity)) per
  rw [prod_mul_distrib] at res
  have le:=(mul_le_mul_of_nonneg_right high (by positivity : (0:ℚ)≤∏p∈H,(2:ℚ)^v n p)).trans res
  have scaled : (3:ℚ)*(∏p∈H,(2:ℚ)^v n p)≤4*(∏p∈H,(p:ℚ)) := by linarith
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast
  exact scaled
#print axioms bound
end UnitaryResearch.CofactorHighProduct
