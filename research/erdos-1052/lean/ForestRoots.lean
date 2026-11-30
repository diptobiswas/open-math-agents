import ForestGeometry

/-! Parity-sensitive geometric bounds for roots supported on 2 and one odd prime. -/

namespace UnitaryResearch.ForestRoots
open Finset UnitaryResearch.ForestGeometry
open scoped BigOperators
set_option maxHeartbeats 1000000

private theorem mono_grid (L : Finset ℕ) {C A B c a b : ℕ}
    (hc : 0<c) (ha : 1<a) (hb : 1<b) (Clo : c≤C) (Alo : a≤A) (Blo : b≤B)
    (h : ∀ q ∈ L, ∃ i j : ℕ, q+1=C*A^i*B^j) :
    ∑ q ∈ L, (2:ℚ)/(q+1) ≤ 2/(c:ℚ)*((a:ℚ)/(a-1))*((b:ℚ)/(b-1)) := by
  have anti {u v : ℕ} (hu : 1<u) (huv : u≤v) : (v:ℚ)/(v-1) ≤ (u:ℚ)/(u-1) := by
    have u1 : (1:ℚ)<u := by exact_mod_cast hu
    have uv : (u:ℚ)≤v := by exact_mod_cast huv
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hC : (0:ℚ)<c := by exact_mod_cast hc
  have hA : (1:ℚ)<a := by exact_mod_cast ha
  have hB : (1:ℚ)<b := by exact_mod_cast hb
  have hBA : (1:ℚ)<B := by exact_mod_cast hb.trans_le Blo
  have hAA : (1:ℚ)<A := by exact_mod_cast ha.trans_le Alo
  refine (grid_bound L C A B (hc.trans_le Clo) (ha.trans_le Alo) (hb.trans_le Blo) h).trans ?_
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hC (by exact_mod_cast Clo))
    (anti ha Alo) (div_nonneg (by positivity) (by linarith)) (by positivity))
    (anti hb Blo) (div_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))

theorem roots_bound {z : ℕ} (hz : 5 ≤ z) (zr : z%3=2) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 7 ≤ q ∧ q%3=1 ∧ ∃ v f : ℕ, 1≤v ∧ q+1=2^v*z^f) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ (151/100)*(36/29) := by
  classical
  let v (q : ℕ) := if H : ∃ v f : ℕ, 1≤v ∧ q+1=2^v*z^f then H.choose else 0
  let f (q : ℕ) := if H : ∃ j : ℕ, 1≤v q ∧ q+1=2^(v q)*z^j then H.choose else 0
  have data q (hq : q ∈ L) : 1≤v q ∧ q+1=2^(v q)*z^(f q) := by
    have hv : ∃ j : ℕ, 1≤v q ∧ q+1=2^(v q)*z^j := by
      simp only [v,dif_pos (hL q hq).2.2]
      exact (hL q hq).2.2.choose_spec
    simpa only [f,dif_pos hv] using hv.choose_spec
  have parity q (hq : q ∈ L) : (v q + f q)%2 = 1 := by
    by_contra bad
    have e : v q + f q = 2*((v q + f q)/2) := by omega
    have modq : (q+1)%3 = 2 := by have := (hL q hq).2.1; omega
    have m : Nat.ModEq 3 z 2 := zr
    have mm := (Nat.ModEq.refl (2^(v q))).mul (m.pow (f q))
    change (2^(v q)*z^(f q))%3 = (2^(v q)*2^(f q))%3 at mm
    rw [← (data q hq).2,←pow_add,e,pow_mul, Nat.pow_mod] at mm
    norm_num at mm
    omega
  let M := L.filter (fun q => f q=0)
  let N := L.filter (fun q => ¬ f q=0)
  have msum : ∑ q ∈ M, (2:ℚ)/(q+1) ≤ 1000/2997 := by
    have h := grid_bound M 8 4 1000 (by decide) (by decide) (by decide) (by
      intro q hq
      obtain ⟨hq,hf⟩ := mem_filter.mp hq
      obtain ⟨vp,eq⟩ := data q hq
      rw [hf,pow_zero,mul_one] at eq
      have odd := parity q hq
      rw [hf,add_zero] at odd
      have hn := (hL q hq).1
      have big : 3≤v q := by
        by_contra! lt
        have one : v q=1 := by omega
        rw [one] at eq
        omega
      have ev : v q=2*((v q-3)/2)+3 := by omega
      refine ⟨(v q-3)/2,0,?_⟩
      calc q+1 = 2^(v q) := eq
           _ = 2^(2*((v q-3)/2)+3) := congrArg (fun k : ℕ => 2^k) ev
           _ = _ := by rw [pow_add,pow_mul]; norm_num; ring)
    norm_num at h ⊢
    exact h
  let U := N.filter (fun q => f q%2=1)
  let V := N.filter (fun q => ¬ f q%2=1)
  have usum : ∑ q ∈ U, (2:ℚ)/(q+1) ≤ 5/36 := by
    have h := mono_grid U (C:=4*z) (A:=4) (B:=z^2) (c:=20) (a:=4) (b:=25)
      (by decide) (by decide) (by decide) (by omega) (by decide) (by nlinarith) (by
        intro q hq
        obtain ⟨hq,odd⟩ := mem_filter.mp hq
        obtain ⟨hq,positive⟩ := mem_filter.mp hq
        obtain ⟨vp,eq⟩ := data q hq
        have par := parity q hq
        have ev : v q=2*((v q-2)/2)+2 := by omega
        have ef : f q=2*(f q/2)+1 := by omega
        refine ⟨(v q-2)/2,f q/2,?_⟩
        calc q+1 = 2^(v q)*z^(f q) := eq
             _ = 2^(2*((v q-2)/2)+2)*z^(2*(f q/2)+1) := by
               exact congrArg₂ (fun i j : ℕ => 2^i*z^j) ev ef
             _ = _ := by simp only [pow_add,pow_mul,pow_one]; norm_num; ring)
    norm_num at h ⊢
    exact h
  have vsum : ∑ q ∈ V, (2:ℚ)/(q+1) ≤ 1/18 := by
    have h := mono_grid V (C:=2*z^2) (A:=4) (B:=z^2) (c:=50) (a:=4) (b:=25)
      (by decide) (by decide) (by decide) (by nlinarith) (by decide) (by nlinarith) (by
        intro q hq
        obtain ⟨hq,even⟩ := mem_filter.mp hq
        obtain ⟨hq,positive⟩ := mem_filter.mp hq
        obtain ⟨vp,eq⟩ := data q hq
        have par := parity q hq
        have ev : v q=2*(v q/2)+1 := by omega
        have ef : f q=2*((f q-2)/2)+2 := by omega
        refine ⟨v q/2,(f q-2)/2,?_⟩
        calc q+1 = 2^(v q)*z^(f q) := eq
             _ = 2^(2*(v q/2)+1)*z^(2*((f q-2)/2)+2) := by
               exact congrArg₂ (fun i j : ℕ => 2^i*z^j) ev ef
             _ = _ := by simp only [pow_add,pow_mul,pow_one]; norm_num; ring)
    norm_num at h ⊢
    exact h
  have nsum : ∑ q ∈ N, (2:ℚ)/(q+1) ≤ 7/36 := by
    have e := sum_filter_add_sum_filter_not N (fun q => f q%2=1) (fun q : ℕ => (2:ℚ)/(q+1))
    change (∑ q ∈ U, _) + (∑ q ∈ V, _) = _ at e
    linarith
  have pm := union_product (L:=M) (fun q hq => (by have := (hL q (mem_filter.mp hq).1).1; omega))
    _ msum (by norm_num)
  have pn := union_product (L:=N) (fun q hq => (by have := (hL q (mem_filter.mp hq).1).1; omega))
    _ nsum (by norm_num)
  have e := prod_filter_mul_prod_filter_not L (fun q => f q=0) (fun q : ℕ => ((q:ℚ)+1)/(q-1))
  rw [← e]
  change (∏ q ∈ M, _) * (∏ q ∈ N, _) ≤ _
  apply mul_le_mul (pm.trans (by norm_num)) (pn.trans (by norm_num)) _ (by norm_num)
  apply prod_nonneg
  intro q hq
  have b : (7:ℚ) ≤ q := by exact_mod_cast (hL q (mem_filter.mp hq).1).1
  exact div_nonneg (by linarith) (by linarith)

#print axioms roots_bound
end UnitaryResearch.ForestRoots
