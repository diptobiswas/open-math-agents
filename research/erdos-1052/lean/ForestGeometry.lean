import NoSingleRepeat

/-! Finite geometric estimates for roots of the simple-prime chains. -/
namespace UnitaryResearch.ForestGeometry
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

private theorem geometric_sum (x : ℚ) (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ∑ i ∈ range k, x ^ i ≤ 1 / (1-x) := by
  have exact_sum : (1-x) * (∑ i ∈ range k, x^i) = 1-x^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  apply (le_div_iff₀ (by linarith)).mpr
  rw [mul_comm, exact_sum]
  linarith [pow_nonneg hx k]

/-- A finite subset of a geometric grid has at most the mass of the entire grid. -/
theorem grid_bound (L : Finset ℕ) (C A B : ℕ) (hc : 0 < C) (ha : 1 < A) (hb : 1 < B)
    (h : ∀ q ∈ L, ∃ i j : ℕ, q+1=C*A^i*B^j) :
    ∑ q ∈ L, (2:ℚ) / (q+1) ≤ (2/(C:ℚ)) * ((A:ℚ)/(A-1)) * ((B:ℚ)/(B-1)) := by
  classical
  let ij (q : ℕ) : ℕ × ℕ := if H : ∃ i j : ℕ, q+1=C*A^i*B^j then
    (H.choose,H.choose_spec.choose) else (0,0)
  have spec (q) (hq : q ∈ L) : q+1=C*A^(ij q).1*B^(ij q).2 := by
    simp only [ij,dif_pos (h q hq)]
    exact (h q hq).choose_spec.choose_spec
  have inj : Set.InjOn ij (L : Set ℕ) := by
    intro q hq r hr eq
    have hq' := spec q hq
    rw [eq,←spec r hr] at hq'
    omega
  let x := (A:ℚ)⁻¹
  let y := (B:ℚ)⁻¹
  let w (t : ℕ × ℕ) : ℚ := (2/(C:ℚ))*x^t.1*y^t.2
  let I := L.sup (fun q => (ij q).1) + 1
  let J := L.sup (fun q => (ij q).2) + 1
  have sub : L.image ij ⊆ range I ×ˢ range J := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun q => (ij q).1) hq)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun q => (ij q).2) hq))⟩
  have a : (1:ℚ) < A := by exact_mod_cast ha
  have b : (1:ℚ) < B := by exact_mod_cast hb
  have c : (0:ℚ) < C := by exact_mod_cast hc
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have y0 : 0 ≤ y := by dsimp [y]; positivity
  have x1 : x < 1 := by change (A:ℚ)⁻¹ < 1; rw [← one_div]; exact (div_lt_one (by linarith : (0:ℚ)<A)).mpr a
  have y1 : y < 1 := by change (B:ℚ)⁻¹ < 1; rw [← one_div]; exact (div_lt_one (by linarith : (0:ℚ)<B)).mpr b
  have htotal : ∑ t ∈ range I ×ˢ range J, w t =
      (2/(C:ℚ))*(∑ i ∈ range I, x^i)*(∑ j ∈ range J, y^j) := by
    rw [sum_product]
    calc (∑ i ∈ range I, ∑ j ∈ range J, w (i,j)) =
          ∑ i ∈ range I, ((2/(C:ℚ))*x^i)*(∑ j ∈ range J, y^j) := by
            apply sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
         _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc
    ∑ q ∈ L, (2:ℚ)/(q+1) = ∑ t ∈ L.image ij, w t := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro q hq
      have e : (q:ℚ)+1 = (C:ℚ)*A^(ij q).1*B^(ij q).2 := by exact_mod_cast spec q hq
      rw [e]; simp only [w,x,y,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring
    _ ≤ ∑ t ∈ range I ×ˢ range J, w t := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => by
      dsimp [w]; positivity)
    _ ≤ _ := by
      rw [htotal]
      have ba := geometric_sum x x0 x1 I
      have bb := geometric_sum y y0 y1 J
      have ea : 1/(1-x) = (A:ℚ)/(A-1) := by dsimp [x]; field_simp
      have eb : 1/(1-y) = (B:ℚ)/(B-1) := by dsimp [y]; field_simp
      rw [ea] at ba
      rw [eb] at bb
      exact mul_le_mul (mul_le_mul_of_nonneg_left ba (by positivity)) bb
        (sum_nonneg fun j _ => pow_nonneg y0 j) (by positivity)

/-- Finite form of the product bound used separately on the two classes of roots. -/
theorem union_product {L : Finset ℕ} (h : ∀ q ∈ L, 2 ≤ q) (s : ℚ)
    (hS : ∑ q ∈ L, (2:ℚ)/(q+1) ≤ s) (lt : s < 1) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ 1/(1-s) := by
  classical
  let x (q : ℕ) : ℚ := 2/(q+1)
  have small q (hq : q ∈ L) : 0 ≤ 1-x q := by
    have le : (2:ℚ) ≤ q := by exact_mod_cast h q hq
    dsimp [x]; have := (div_le_one (by linarith : (0:ℚ) < q+1)).mpr (by linarith : (2:ℚ) ≤ q+1)
    linarith
  have lower (T : Finset ℕ) (sub : T ⊆ L) : 1 - ∑ q ∈ T, x q ≤ ∏ q ∈ T, (1-x q) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T out ih =>
      have qt := sub (mem_insert_self q T)
      have ih' := ih (fun t ht => sub (mem_insert_of_mem ht))
      rw [sum_insert out,prod_insert out]
      have le := mul_le_mul_of_nonneg_left ih' (small q qt)
      have extra : 0 ≤ x q * ∑ t ∈ T, x t := by dsimp [x]; positivity
      linarith
  have pos : 0 < 1-s := by linarith
  have le : 1-s ≤ ∏ q ∈ L, (1-x q) := by linarith [lower L (by rfl)]
  have ne q (hq : q ∈ L) : (q:ℚ)-1 ≠ 0 := by
    have : (2:ℚ) ≤ q := by exact_mod_cast h q hq
    linarith
  have cancel : (∏ q ∈ L, (((q:ℚ)+1)/(q-1))) * ∏ q ∈ L, (1-x q) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro q hq
    dsimp [x]; field_simp [ne q hq]; ring
  have pp : 0 ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) := by
    apply prod_nonneg
    intro q hq
    have : (2:ℚ) ≤ q := by exact_mod_cast h q hq
    exact div_nonneg (by linarith) (by linarith)
  apply (le_div_iff₀ pos).mpr
  exact (mul_le_mul_of_nonneg_left le pp).trans_eq cancel

#print axioms grid_bound
#print axioms union_product
end UnitaryResearch.ForestGeometry
