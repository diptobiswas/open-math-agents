import SemiprimeSupportCertificate
/-! Each interval [m,3m) of odd parts of p-1 can use at most one
distinct value per exceptional shifted half. -/
namespace UnitaryResearch.SemiprimeCoreWidth
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression
set_option maxHeartbeats 1300000
def bad (n : ℕ) :=(others n).filter (fun p => ¬(Half n p).Prime)
def region (n m : ℕ) :=(others n).filter (fun p => m ≤ core p)
def band (n m : ℕ) :=(region n m).filter (fun p => core p < 3*m)
theorem distinct {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (_mp : 0 < m) :
    ((band n m).image core).card  ≤  (bad n).card :=by
  classical
  let U:=region n m
  let A:=U\bad n
  let I:=A.image (Half n)
  let H:=U\I
  have other {p} (hp : p∈U) : p∈others n :=(mem_filter.mp hp).1
  have honest {p} (hp : p∈A) : (Half n p).Prime :=by
    by_contra no
    have e:=mem_sdiff.mp hp
    exact e.2 (mem_filter.mpr ⟨other e.1,no⟩)
  have into : I⊆U :=by
    intro q hq;obtain ⟨p,pa,rfl⟩:=mem_image.mp hq
    have pu:=(mem_sdiff.mp pa).1
    have ins:=sends_other hn (other pu) (honest pa)
    have qg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp ins).1)).two_le
    have cp : 0 < core (Half n p) :=Nat.ordCompl_pos 2 (by omega)
    exact mem_filter.mpr ⟨ins,(mem_filter.mp pu).2.trans (Nat.le_of_dvd cp (grow (other pu)))⟩
  have inj : Set.InjOn (Half n) (A:Set ℕ) :=by
    intro p hp q hq eq
    have po:=(mem_sdiff.mp (other (mem_sdiff.mp hp).1)).1
    have qo:=(mem_sdiff.mp (other (mem_sdiff.mp hq).1)).1
    exact ComponentModel.inject po qo (by have a:=(routing po).2;have b:=(routing qo).2;omega)
  have holes : H.card  ≤  (bad n).card :=by
    have count:=Finset.card_image_of_injOn inj
    have partition:=Finset.card_sdiff_add_card_inter U (bad n)
    have less:=Finset.card_le_card (inter_subset_right (s₁:=U) (s₂:=bad n))
    change I.card=A.card at count
    change A.card+(U∩bad n).card=U.card at partition
    have cut:=Finset.card_sdiff_add_card_eq_card into
    change H.card+I.card=U.card at cut
    omega
  have cover : (band n m).image core⊆H.image core :=by
    intro d hd
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hd
    let T:=U.filter (fun z => core z=core p)
    have b:=mem_filter.mp hp
    have pt : p∈T :=mem_filter.mpr ⟨b.1,rfl⟩
    by_contra no
    have incl : T⊆T.image (Half n) :=by
      intro q hq
      obtain ⟨qu,e⟩:=mem_filter.mp hq
      have qi : q∈I :=by
        by_contra miss
        exact no (mem_image.mpr ⟨q,mem_sdiff.mpr ⟨qu,miss⟩,e⟩)
      obtain ⟨z,za,ze⟩:=mem_image.mp qi
      have zu:=(mem_sdiff.mp za).1
      have div:=grow (other zu)
      rw [ze,e] at div
      have zlow:=(mem_filter.mp zu).2
      have pos : 0 < core p :=by have :=(mem_filter.mp b.1).2;omega
      have equal : core z=core p :=by
        obtain ⟨u,eu⟩:=div
        by_cases one : u=1
        · simpa [one] using eu.symm
        · have pp:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp (other b.1)).1)).two_le
          have nod : ¬2 ∣ core p :=Nat.not_dvd_ordCompl Nat.prime_two (by omega)
          have ug : 3 ≤ u :=by
            by_contra! bad
            interval_cases u
            · simp at eu;omega
            · contradiction
            · exact nod (eu ▸ dvd_mul_left ..)
          have le:=Nat.mul_le_mul_left (core z) ug
          omega
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨zu,equal⟩,ze⟩
    have iso : T=T.image (Half n) :=eq_of_subset_of_card_le incl Finset.card_image_le
    have empty : T=∅ :=empty_of_stable (fun _ hm => other (mem_filter.mp hm).1)
      (fun z hz => iso ▸ mem_image_of_mem (Half n) hz)
    rw [empty] at pt;exact Finset.notMem_empty _ pt
  exact (card_le_card cover).trans (Finset.card_image_le.trans holes)
#print axioms distinct
end UnitaryResearch.SemiprimeCoreWidth
