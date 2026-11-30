import CoprimeChainAbundancy
/-! Two consecutive divisibility chains of odd exact powers together
contribute strictly less than 399/200, without an exponent or length cutoff. -/
namespace UnitaryResearch.CofactorTwoChainEnvelope
open Nat Finset UnitaryResearch.ComponentModel
open UnitaryResearch.CoprimeChainAbundancy (Rel gain weightBound envelope)
open UnitaryResearch.SparseKernel (weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti)
set_option maxHeartbeats 3500000
private def small : List ℕ :=[3,5,7,9,11,13,15,17]
private theorem options : ∀A∈small.sublists,∀y∈small,A≠[] → A.IsChain Rel → (∀x∈A,x<y) →
    (A++[y]).Pairwise Nat.Coprime →
    gain A*weight y ≤ 399/200 ∨ (A=[3] ∧ y=5) ∨ (A=[3,5] ∧ y=7) :=by decide +kernel
private theorem gpos {n : ℕ} (A : List ℕ) (sub : ∀t∈A,t∈P n) : 0<gain A :=by
  induction A with
  | nil => decide
  | cons x xs ih =>
    change 0<(1+1/(x:ℚ))*gain xs
    exact mul_pos (by positivity) (ih (fun t ht => sub t (List.mem_cons_of_mem _ ht)))
private theorem avoid {n p z : ℕ} (pr : p.Prime) (pm : p∈P n) (zm : z∈P n) (ne : p≠z) : ¬p∣z :=
  pr.coprime_iff_not_dvd.mp (coprime pm zm ne)
private theorem hard {n : ℕ} (T : List ℕ) (sub : ∀t∈3::5::7::T,t∈P n) (ch : (7::T).IsChain Rel) :
    (8/5:ℚ)*gain (7::T)<399/200 :=by
  cases T with
  | nil => norm_num [gain]
  | cons z zs =>
    have h:=List.isChain_cons_cons.mp ch
    have sz (t) (ht : t∈z::zs) :=sub t (by simp only [List.mem_cons] at ht ⊢;tauto)
    have dz : 7∣z+1 :=h.1
    by_cases z13 : z=13
    · subst z
      cases zs with
      | nil => norm_num [gain]
      | cons w ws =>
        have hw:=List.isChain_cons_cons.mp h.2
        have sw (t) (ht : t∈w::ws) :=sz t (List.mem_cons_of_mem _ ht)
        have dw : 13∣w+1 :=hw.1
        have wm:=sw w (by simp)
        have ow:=Nat.odd_iff.mp (component wm).1
        have wl : 7<w :=by have :=(component wm).2.2;omega
        have n3:=avoid Nat.prime_three (sub 3 (by simp)) wm (by omega)
        have n5:=avoid (by decide : Nat.Prime 5) (sub 5 (by simp)) wm (by omega)
        have n7:=avoid (by decide : Nat.Prime 7) (sub 7 (by simp)) wm (by omega)
        by_cases w103 : w=103
        · subst w;cases ws with
          | nil => norm_num [gain]
          | cons v vs =>
            have hv:=List.isChain_cons_cons.mp hw.2
            have sv (t) (ht : t∈v::vs) :=sw t (List.mem_cons_of_mem _ ht)
            have dv : 103∣v+1 :=hv.1
            have vm:=sv v (by simp)
            have ov:=Nat.odd_iff.mp (component vm).1
            have vl : 5<v :=by have :=(component vm).2.2;omega
            have nv3:=avoid Nat.prime_three (sub 3 (by simp)) vm (by omega)
            have nv5:=avoid (by decide : Nat.Prime 5) (sub 5 (by simp)) vm (by omega)
            have big : 617 ≤ v :=by
              by_contra! low
              exact (by decide +kernel : ∀v∈range 617,v%2=1 → 103∣v+1 → ¬3∣v → ¬5∣v → False) v (mem_range.mpr low) ov dv nv3 nv5
            have tail:=(weightBound sv hv.2).trans_le (B_anti (a:=617) (by decide) big)
            change gain (v::vs)<((617:ℚ)+1)/(617-1) at tail
            change (8/5:ℚ)*((1+1/7)*((1+1/13)*((1+1/103)*gain (v::vs))))<_
            linarith
        · have big : 181 ≤ w :=by
            by_contra! low
            exact w103 ((by decide +kernel : ∀w∈range 181,w%2=1 → 13∣w+1 → ¬3∣w → ¬5∣w → ¬7∣w → w=103)
              w (mem_range.mpr low) ow dw n3 n5 n7)
          have tail:=(weightBound sw hw.2).trans_le (B_anti (a:=181) (by decide) big)
          change gain (w::ws)<((181:ℚ)+1)/(181-1) at tail
          change (8/5:ℚ)*((1+1/7)*((1+1/13)*gain (w::ws)))<_
          linarith
    · have zm:=sz z (by simp)
      have zl : 27 ≤ z :=by have :=(component zm).2.2;have :=Nat.odd_iff.mp (component zm).1;omega
      have tail:=(weightBound sz h.2).trans_le (B_anti (a:=27) (by decide) zl)
      change gain (z::zs)<((27:ℚ)+1)/(27-1) at tail
      change (8/5:ℚ)*((1+1/7)*gain (z::zs))<_
      linarith
theorem two {n : ℕ} (A B : List ℕ) (sub : ∀t∈A++B,t∈P n) (order : (A++B).Pairwise (·<·))
    (ca : A.IsChain Rel) (cb : B.IsChain Rel) : gain A*gain B<399/200 :=by
  have sa t (h : t∈A):=sub t (List.mem_append_left _ h)
  have sb t (h : t∈B):=sub t (List.mem_append_right _ h)
  have ap:=gpos A sa
  have ea:=envelope A sa ca
  by_cases empty : A=[]
  · subst A;simpa [gain] using (envelope B sb cb).trans (by norm_num : (16/9:ℚ)<399/200)
  cases B with
  | nil => simpa [gain] using ea.trans (by norm_num : (16/9:ℚ)<399/200)
  | cons y ys =>
    have top:=weightBound sb cb
    by_cases high : 19 ≤ y
    · have cap:=top.trans_le (B_anti (a:=19) (by decide) high)
      change gain (y::ys)<((19:ℚ)+1)/(19-1) at cap
      have m:=mul_le_mul ea.le cap.le (gpos _ sb).le (by norm_num)
      linarith
    have above x (hx : x∈A) : x<y :=(List.pairwise_append.mp order).2.2 _ hx _ (by simp)
    have contained {t : ℕ} (ht : t∈P n) (lo : t<19) : t∈small :=by
      have odd:=Nat.odd_iff.mp (component ht).1
      have floor:=(component ht).2.2
      simp only [small,List.mem_cons,List.not_mem_nil,or_false];omega
    have cp : (A++y::ys).Pairwise Nat.Coprime :=by
      apply order.nodup.pairwise_of_forall_ne
      intro x hx z hz ne;exact coprime (sub x hx) (sub z hz) ne
    have apair : (A++[y]).Pairwise Nat.Coprime :=by
      rw [List.pairwise_append] at cp ⊢
      exact ⟨cp.1,by simp,fun x hx z hz => cp.2.2 x hx z (by simpa using Or.inl (List.mem_singleton.mp hz) : z∈y::ys)⟩
    have asub : A.Sublist small :=List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (List.pairwise_append.mp order).1.nodup (fun t ht => contained (sa t ht) (by have :=above t ht;omega)))
      ((List.pairwise_append.mp order).1.imp (R:=fun x y : ℕ => x<y) (S:=fun x y : ℕ => x≤y) (fun h => Nat.le_of_lt h)) (by decide +kernel)
    rcases options A (List.mem_sublists.mpr asub) y (contained (sb y (by simp)) (by omega)) empty ca above apair with generic|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (mul_lt_mul_of_pos_left top ap).trans_le generic
    · have whole : (3::5::ys).IsChain Rel :=List.isChain_cons_cons.mpr ⟨by decide,cb⟩
      have e:=envelope (3::5::ys) sub whole
      calc gain [3]*gain (5::ys)=gain (3::5::ys) :=by simp [gain]
           _<_ :=e.trans (by norm_num : (16/9:ℚ)<399/200)
    · have z:=hard ys sub cb
      norm_num [gain] at z ⊢;exact z
#print axioms two
end UnitaryResearch.CofactorTwoChainEnvelope
