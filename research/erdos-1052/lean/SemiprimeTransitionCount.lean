import SemiprimeUnitaryGrowth

/-! Rank charges telescope over the injective graph of prime shifted halves. -/
namespace UnitaryResearch.SemiprimeTransitionCount
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeCoreWidth UnitaryResearch.SemiprimeUnitaryGrowth
set_option maxHeartbeats 1600000

def changes (n : ℕ) :=(good n).filter (fun p => core p≠core (Half n p))
def flat (n : ℕ) :=good n\changes n
def cost (n : ℕ) :=∑p∈bad n,rank p

theorem inject {n : ℕ} : Set.InjOn (Half n) (others n:Set ℕ) :=by
  intro p hp q hq eq
  have po:=(mem_sdiff.mp hp).1
  have qo:=(mem_sdiff.mp hq).1
  apply ComponentModel.inject po qo
  have :=(routing po).2
  have :=(routing qo).2
  omega

theorem paid {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : (changes n).card≤cost n :=by
  let A:=good n
  let f:=Half n
  let extra (p : ℕ) :=if core p≠core (f p) then 1 else 0
  have to_ : A.image f⊆others n :=by
    intro q hq;obtain ⟨p,pm,rfl⟩:=mem_image.mp hq;exact (source hn pm).2.1
  have inj : Set.InjOn f (A:Set ℕ) :=inject.mono (show A⊆others n from sdiff_subset)
  have point p (hp : p∈A) : rank p+extra p≤rank (f p) :=by
    unfold extra
    split
    · rename_i ne;exact rank_step hn hp ne
    · rename_i ve;have same:=not_ne_iff.mp ve
      simp only [rank,same,add_zero,le_refl]
  have upper:=sum_le_sum point
  rw [sum_add_distrib] at upper
  have available:=sum_le_sum_of_subset (f:=rank) to_
  rw [sum_image inj] at available
  have spare:=sum_sdiff (f:=rank) (show bad n⊆others n from filter_subset ..)
  have ct : (∑p∈A,extra p)=(changes n).card :=by
    simp only [A,extra,f,changes,card_filter]
  change (∑p∈A,rank p)+cost n=∑p∈others n,rank p at spare
  omega

theorem same {n p : ℕ} (hp : p∈flat n) : core p=core (Half n p) :=by
  obtain ⟨hm,out⟩:=mem_sdiff.mp hp
  by_contra ne;exact out (mem_filter.mpr ⟨hm,ne⟩)

theorem width {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ((others n).image core).card≤(bad n).card+(changes n).card :=by
  let I:=(flat n).image (Half n)
  let J:=others n\I
  have fl : flat n⊆good n :=sdiff_subset
  have go : good n⊆others n :=sdiff_subset
  have ins : I⊆others n :=by
    intro q hq;obtain ⟨p,hp,rfl⟩:=mem_image.mp hq;exact (source hn (fl hp)).2.1
  have cover : (others n).image core⊆J.image core :=by
    intro c hc;obtain ⟨p,hp,rfl⟩:=mem_image.mp hc
    let T:=(others n).filter (fun z => core z=core p)
    have pt : p∈T :=mem_filter.mpr ⟨hp,rfl⟩
    by_contra miss
    have closed : T⊆T.image (Half n) :=by
      intro q hq;obtain ⟨qo,key⟩:=mem_filter.mp hq
      have qi : q∈I :=by
        by_contra no;exact miss (mem_image.mpr ⟨q,mem_sdiff.mpr ⟨qo,no⟩,key⟩)
      obtain ⟨z,hz,ze⟩:=mem_image.mp qi
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨go (fl hz),(same hz).trans ((congrArg core ze).trans key)⟩,ze⟩
    have eq:=eq_of_subset_of_card_le closed Finset.card_image_le
    have empty : T=∅ :=empty_of_stable (filter_subset ..) (fun q hq => eq ▸ mem_image_of_mem (Half n) hq)
    rw [empty] at pt;exact Finset.notMem_empty _ pt
  have holes:=card_sdiff_add_card_eq_card ins
  have sz:=Finset.card_image_of_injOn (inject.mono (fl.trans go))
  change I.card=(flat n).card at sz
  change J.card+I.card=(others n).card at holes
  have b:=card_sdiff_add_card_eq_card (show bad n⊆others n from filter_subset ..)
  change (good n).card+(bad n).card=(others n).card at b
  have v:=card_sdiff_add_card_eq_card (show changes n⊆good n from filter_subset ..)
  change (flat n).card+(changes n).card=(good n).card at v
  have h:=(card_le_card cover).trans Finset.card_image_le
  omega

#print axioms paid
#print axioms width
end UnitaryResearch.SemiprimeTransitionCount
