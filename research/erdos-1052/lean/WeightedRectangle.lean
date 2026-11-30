import OddNine
/-! Omit forbidden bases and previously excluded components from the finite rectangle. -/
namespace UnitaryResearch.WeightedRectangle
open Finset UnitaryResearch.SparseKernel
set_option maxHeartbeats 1800000
theorem bound (β : ℕ → ℚ) (oneβ : ∀ q,7≤q → 1≤β q) (leβ : ∀ q,7≤q → β q≤weight q) (keep : ℕ → Bool) {z V J : ℕ} (hz : 1<z) {L : Finset ℕ}
    (data : ∀ q∈L,7≤q ∧ q%3=1 ∧ IsPrimePow q ∧ ∃ v j : ℕ,1≤v ∧ q+1=2^v*z^j)
    (ok : ∀ q∈L,keep q=true) (gap : SmoothRectangle.loss z V J<1) :
    (∏ q∈L,β q) ≤ (∏ q∈(SmoothRectangle.box z V J).filter (fun q => keep q=true),β q)*(1/(1-SmoothRectangle.loss z V J)) := by
  classical
  let tag (q : ℕ) := if h : ∃ v j : ℕ,1≤v ∧ q+1=2^v*z^j then (h.choose,h.choose_spec.choose) else (0,0)
  have spec q (hq : q∈L) : 1≤(tag q).1 ∧ q+1=2^(tag q).1*z^(tag q).2 := by
    have ex := (data q hq).2.2.2
    simpa only [tag,dif_pos ex] using ex.choose_spec.choose_spec
  let S := L.filter (fun q => (tag q).1<V ∧ (tag q).2<J)
  let T := L.filter (fun q => ¬((tag q).1<V ∧ (tag q).2<J))
  have sub : S⊆(SmoothRectangle.box z V J).filter (fun q => keep q=true) := by
    intro q hq
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hq
    have eq := (spec q hl).2
    apply mem_filter.mpr
    refine ⟨?_,ok q hl⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨tag q,mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩,by change 2^(tag q).1*z^(tag q).2-1=q; omega⟩,
      (data q hl).1,(data q hl).2.1,(data q hl).2.2.1⟩
  have fin : (∏ q∈S,β q) ≤ ∏ q∈(SmoothRectangle.box z V J).filter (fun q => keep q=true),β q := by
    have split := prod_sdiff (f:=β) sub
    have one : 1≤∏ q∈(SmoothRectangle.box z V J).filter (fun q => keep q=true) \ S,β q :=
      one_le_prod (fun q hq => oneβ q (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).2.1)
    have zero : 0≤∏ q∈S,β q := prod_nonneg (fun q hq => (zero_le_one).trans
      (oneβ q (mem_filter.mp (mem_filter.mp (sub hq)).1).2.1))
    rw [←split]
    exact le_mul_of_one_le_left zero one
  let A := T.filter (fun q => V≤(tag q).1)
  let B := T.filter (fun q => ¬V≤(tag q).1)
  have fa := ForestGeometry.grid_bound A (2^V) 2 z (by positivity) (by decide) hz (by
    intro q hq
    obtain ⟨ht,hv⟩ := mem_filter.mp hq
    have eq := (spec q (mem_filter.mp ht).1).2
    refine ⟨(tag q).1-V,(tag q).2,?_⟩
    rw [←pow_add,show V+((tag q).1-V)=(tag q).1 by omega,eq])
  have fb := ForestGeometry.grid_bound B (2*z^J) 2 z (by positivity) (by decide) hz (by
    intro q hq
    obtain ⟨ht,hv⟩ := mem_filter.mp hq
    obtain ⟨hl,hj⟩ := mem_filter.mp ht
    obtain ⟨one,eq⟩ := spec q hl
    have fj : J≤(tag q).2 := by omega
    refine ⟨(tag q).1-1,(tag q).2-J,?_⟩
    calc q+1 = 2^(tag q).1*z^(tag q).2 := eq
         _ = (2^1*2^((tag q).1-1))*(z^J*z^((tag q).2-J)) := by rw [←pow_add,←pow_add]; congr 2 <;> omega
         _ = _ := by ring)
  push_cast at fa fb
  have sum : (∑ q∈T,(2:ℚ)/(q+1))≤SmoothRectangle.loss z V J := by
    rw [←sum_filter_add_sum_filter_not T (fun q => V≤(tag q).1)]
    exact add_le_add fa fb
  have tail := ForestGeometry.union_product (L:=T) (fun q hq => by have := (data q (mem_filter.mp hq).1).1; omega) _ sum gap
  rw [←prod_filter_mul_prod_filter_not L (fun q => (tag q).1<V ∧ (tag q).2<J)]
  change (∏ q∈S,β q)*(∏ q∈T,β q)≤_
  have trans : (∏ q∈T,β q)≤∏ q∈T,weight q := prod_le_prod
    (fun q hq => (zero_le_one).trans (oneβ q (data q (mem_filter.mp hq).1).1))
    (fun q hq => leβ q (data q (mem_filter.mp hq).1).1)
  apply mul_le_mul fin (trans.trans tail)
  · exact prod_nonneg (fun q hq => (zero_le_one).trans (oneβ q (data q (mem_filter.mp hq).1).1))
  · exact prod_nonneg (fun q hq => (zero_le_one).trans (oneβ q (mem_filter.mp (mem_filter.mp hq).1).2.1))

#print axioms bound
end UnitaryResearch.WeightedRectangle
