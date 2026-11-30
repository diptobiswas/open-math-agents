import SemiprimeClassTail

/-! A computable ceiling for one recipient class. The first few
doublings are tested individually and the remaining prices telescope. -/
namespace UnitaryResearch.SemiprimeFinitePrices
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.SemiprimePrice UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeOneEnvelope (group)
set_option maxHeartbeats 1600000

def eligible (u : ℕ) : Bool :=
  let q:=u+1
  let x:=2*u+1
  let p:=x.minFac
  decide (q.minFac=q ∧ 5<p ∧ (p=x ∨ p^2∣x))

theorem allowed {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hit : u∈sent n) :
    eligible u=true :=by
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hit
  obtain ⟨op,qo,qp,x,qh⟩:=source hn hp
  have pf:=mem_of_mem_erase (mem_sdiff.mp op).1
  have pr:=Nat.prime_of_mem_primeFactors pf
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
  have n2:=ne_of_mem_erase (mem_sdiff.mp op).1
  have n3 : p≠3 :=fun e => (mem_sdiff.mp op).2 (by simp [e])
  have n5 : p≠5 :=fun e => (mem_sdiff.mp op).2 (by simp [e])
  have odd:=Nat.odd_iff.mp (pr.odd_of_ne_two n2)
  have pos:=pr.two_le
  unfold eligible
  apply decide_eq_true
  rw [←qh,x,value_min pf]
  refine ⟨qp.minFac_eq,by omega,?_⟩
  by_cases one : n.factorization p=1
  · left;simp [X,one]
  · right;exact pow_dvd_pow p (by omega)

def cap (c : ℕ) : ℕ → ℕ → ℚ
  | 0,h => room (2^h*c)
  | j+1,h =>
    let u:=2^h*c
    (if eligible u then price u else 1)*cap c j (h+1)

theorem advance {c u h n : ℕ} (mem : u∈fiber n c) (lt : 2^h*c<u) :
    2^(h+1)*c ≤ u :=by
  have eq:=Nat.ordProj_mul_ordCompl_eq_self u 2
  change 2^u.factorization 2*oddPart u=u at eq
  rw [(mem_filter.mp mem).2] at eq
  have hi : h<u.factorization 2 :=by
    by_contra! opp
    have :=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) opp)
    omega
  exact eq ▸ Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) hi)

theorem below {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cp : 0<c) (j h : ℕ)
    (U : Finset ℕ) (sub : U⊆fiber n c) (low : ∀u∈U, 2^h*c≤u) :
    (∏u∈U,price u)≤cap c j h :=by
  induction j generalizing h U with
  | zero =>
    exact single U (2^h*c) (Nat.mul_pos (by positivity) cp) low
      (fun a ha b hb => phase a (sub ha) b (sub hb))
  | succ j ih =>
    let u:=2^h*c
    let V:=U.erase u
    have hi v (hv : v∈V) : 2^(h+1)*c ≤ v :=by
      have hm:=mem_of_mem_erase hv
      exact advance (sub hm) (lt_of_le_of_ne (low v hm) (ne_of_mem_erase hv).symm)
    have rest:=ih (h+1) V (erase_subset _ _ |>.trans sub) hi
    change (∏v∈U,price v)≤(if eligible u then price u else 1)*cap c j (h+1)
    by_cases present : u∈U
    · have el:=allowed hn (mem_filter.mp (sub present)).1
      rw [el,if_pos rfl,←mul_prod_erase U price present]
      exact mul_le_mul_of_nonneg_left rest (by dsimp [price];positivity)
    · change (∏v∈U.erase u,price v)≤_ at rest
      rw [erase_eq_of_notMem present] at rest
      have nn : 0≤cap c j (h+1) :=(prod_nonneg (fun v (_ : v∈U) => by unfold price;positivity)).trans rest
      apply rest.trans
      split
      · apply le_mul_of_one_le_left nn
        unfold price;linarith only [show (0:ℚ)≤1/(2*(u:ℚ)+1) by positivity]
      · simp

theorem bound {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cp : 0<c) (j : ℕ) :
    group n c ≤ cap c j 1 :=
  below hn cp j 1 _ (by rfl) (fun _ hu => by simpa using lower hn hu)

#print axioms bound
end UnitaryResearch.SemiprimeFinitePrices
