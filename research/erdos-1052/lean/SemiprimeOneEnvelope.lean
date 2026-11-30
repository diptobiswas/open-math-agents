import SemiprimeGoodFibers
/-! All semiprime-shift bases beyond 5 contribute at most 679/572
when at most one other base beyond 5 has a composite shifted half. -/
namespace UnitaryResearch.SemiprimeOneEnvelope
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimePrice UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.CofactorWindowBound (gain)
set_option maxHeartbeats 1700000
def group (n c : ℕ) :=∏u∈fiber n c,price u
theorem nonneg (n c : ℕ) : 0  ≤  group n c :=prod_nonneg (fun _ _ => by dsimp [price];positivity)
theorem basic {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cp : 0<c) :
    group n c  ≤  1+budget c :=by
  have h:=single (fiber n c) (2*c) (by omega) (fun _ hu => lower hn hu) phase
  simpa only [group,room,budget,Nat.cast_mul,Nat.cast_ofNat] using h
theorem three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    group n 3  ≤  (14/13)*(97/96) :=by
  let U:=fiber n 3
  have high u (hu : u∈U.erase 6) : 96 ≤ u :=by
    have uf:=mem_of_mem_erase hu
    obtain ⟨us,key⟩:=mem_filter.mp uf
    have v:=(data hn us)
    have lb:=lower hn uf
    have ne:=ne_of_mem_erase hu
    have dec:=Nat.ordProj_mul_ordCompl_eq_self u 2
    change 2^u.factorization 2*oddPart u=u at dec
    change oddPart u=3 at key;rw [key] at dec
    let b:=u.factorization 2
    change 2^b*3=u at dec
    by_cases large : 5  ≤  b
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) large;norm_num only [Nat.reducePow] at h;omega
    · have pr:=(data hn us).2.2.2.2.1
      have no:=v.2.2.2.2.2
      have ng : u≠24 ∧ u≠48 :=⟨fun e => by rw [e] at pr;exact (by decide : ¬Nat.Prime 25) pr,fun e => by rw [e] at pr;exact (by decide : ¬Nat.Prime 49) pr⟩
      interval_cases b <;> norm_num at dec <;> omega
  have tail:=single (U.erase 6) 96 (by decide) high (fun a ha b hb => phase a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  change (∏u∈U,price u) ≤ _
  by_cases has : 6∈U
  · rw [←mul_prod_erase U price has]
    have h:=mul_le_mul_of_nonneg_left tail (show 0 ≤ price 6 by norm_num [price])
    norm_num [price,room] at h ⊢;exact h
  · rw [erase_eq_of_notMem has] at tail
    norm_num [room] at tail ⊢;linarith
theorem envelope {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (one : (bad n).card ≤ 1) :
    gain n (good n) ≤ 679/572 :=by
  let C:=classes n
  let U:=C.erase 3
  have lo c (hm : c∈U) : 9 ≤ c :=by
    have neq:=ne_of_mem_erase hm
    have mem:=mem_of_mem_erase hm
    obtain ⟨u,us,e⟩:=mem_image.mp mem
    have v:=data hn us
    have div:=v.2.1;have po:=v.2.2.1
    have no : ¬2∣oddPart u :=Nat.not_dvd_ordCompl Nat.prime_two (by have :=v.2.2.2.2.1.two_le;omega)
    rw [e] at div po no
    obtain ⟨z,ez⟩:=div
    by_contra! sm
    have two : c=6 :=by omega
    exact no (two ▸ (by decide : 2∣6))
  have spacing : Spread 3 U :=fun a ha b hb => spaced hn one a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  have mass:=thirds U 9 (by decide) lo spacing
  have mult:=product U
  let V:=∏c∈U,(1+budget c)
  have vp : 0 ≤ V :=prod_nonneg (fun c _ => by unfold budget;positivity)
  have sm : V ≤ 12/11 :=by
    norm_num at mass
    change (1-∑c∈U,budget c)*V ≤ 1 at mult
    nlinarith only [mul_le_mul_of_nonneg_right mass vp,mult]
  have other : (∏c∈U,group n c) ≤ 12/11 :=
    (prod_le_prod (fun c _ => nonneg n c) (fun c hc => basic hn (by have :=lo c hc;omega))).trans sm
  have eq : (∏c∈C,group n c)=∏u∈sent n,price u :=
    Finset.prod_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem oddPart hu) price
  rw [translate hn,←eq]
  by_cases yes : 3∈C
  · rw [←mul_prod_erase C (group n) yes]
    have g:=mul_le_mul (three hn) other (prod_nonneg (fun c _ => nonneg n c)) (by norm_num)
    norm_num at g ⊢;exact g
  · change (∏c∈C.erase 3,group n c) ≤ 12/11 at other
    rw [erase_eq_of_notMem yes] at other
    linarith only [other]
#print axioms envelope
end UnitaryResearch.SemiprimeOneEnvelope
