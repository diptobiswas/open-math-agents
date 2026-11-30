import SemiprimeTwoRoots
import SemiprimeTransitionCount
/-! An injectively routed set with one unassigned terminal is a
single directed path, since closed nonempty subsets are impossible. -/
namespace UnitaryResearch.SemiprimeRootPath
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers
set_option maxHeartbeats 1700000

theorem path {n : ℕ} (V : Finset ℕ) (sub : V⊆others n)
    (b : ℕ) (bm : b∈V) (send : ∀p∈V,p≠b → Half n p∈V) :
    ∃L : List ℕ,(L++[b]).Nodup ∧ (L++[b]).toFinset=V ∧
      (L++[b]).IsChain (fun p q => Half n p=q) :=by
  classical
  induction V using Finset.strongInductionOn generalizing b with
  | _ V ih =>
    let W:=V.erase b
    by_cases ne : W.Nonempty
    · have existsP : ∃p∈W,Half n p=b :=by
        by_contra! none
        have cl p (hp : p∈W) : Half n p∈W :=mem_erase.mpr ⟨none p hp,send p (mem_of_mem_erase hp) (ne_of_mem_erase hp)⟩
        have emp:=empty_of_stable ((erase_subset b V).trans sub) cl
        exact ne.ne_empty emp
      obtain ⟨t,tm,edge⟩:=existsP
      have within p (hp : p∈W) (pt : p≠t) : Half n p∈W :=by
        refine mem_erase.mpr ⟨fun eq => pt (SemiprimeTransitionCount.inject (sub (mem_of_mem_erase hp))
          (sub (mem_of_mem_erase tm)) (eq.trans edge.symm)),send p (mem_of_mem_erase hp) (ne_of_mem_erase hp)⟩
      obtain ⟨L,nd,cover,ch⟩:=ih W (erase_ssubset bm) ((erase_subset b V).trans sub) t tm within
      have out : b∉L++[t] :=fun h => (ne_of_mem_erase (show b∈W from cover ▸ List.mem_toFinset.mpr h)) rfl
      refine ⟨L++[t],List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_,?_⟩
      · intro x hx y hy eq;have e : y=b :=by simpa using hy
        exact out ((eq.trans e) ▸ hx)
      · rw [List.toFinset_append,cover];simp [W,bm]
      · rw [List.append_assoc];exact List.isChain_append_cons_cons.mpr ⟨ch,edge,by simp⟩
    · have emp:=not_nonempty_iff_eq_empty.mp ne
      have eq:=insert_erase bm
      change insert b W=V at eq
      rw [emp] at eq
      exact ⟨[],by simp,by simpa using eq,by simp⟩

def side (n : ℕ) : Finset ℕ:=if n.factorization 13=1 then {7,13} else {7}
def rest (n : ℕ) :=others n\side n

theorem bad_roots {n b : ℕ} (two : (bad n).card≤2) (big : 1000<b)
    (seven : 7∈bad n) (bm : b∈bad n) : bad n={7,b} :=by
  have v : ({7,b}:Finset ℕ)⊆bad n :=by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro seven bm
  have ct : ({7,b}:Finset ℕ).card=2 :=by simp [show 7≠b by omega]
  exact (eq_of_subset_of_card_le v (by omega)).symm

theorem live {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) (bm : b∈bad n) (big : 1000<b) :
    b∈rest n ∧ ∀p∈rest n,p≠b → p∈good n ∧ Half n p∈rest n :=by
  obtain ⟨seven,_,_,_⟩:=SemiprimeTwoRoots.seven hn two high bm big
  have bs:=bad_roots two big seven bm
  have out7 : 7∈side n :=by unfold side;split <;> simp
  refine ⟨mem_sdiff.mpr ⟨(mem_filter.mp bm).1,by unfold side;split <;> simp <;> omega⟩,?_⟩
  intro p hp pb
  obtain ⟨op,out⟩:=mem_sdiff.mp hp
  have p7 : p≠7 :=fun e => out (e ▸ out7)
  have gp : p∈good n :=mem_sdiff.mpr ⟨op,by simp [bs,p7,pb]⟩
  have src:=source hn gp
  refine ⟨gp,mem_sdiff.mpr ⟨src.2.1,fun hit => ?_⟩⟩
  have po:=(mem_sdiff.mp op).1
  have pf:=mem_of_mem_erase po
  have xx : 2*Half n p-1=X n p :=by have :=(routing po).2;omega
  have mf:=value_min pf
  have forbid7 : Half n p≠7 :=by
    intro eq
    have val : X n p=13 :=by omega
    rw [val,show Nat.minFac 13=13 by decide +kernel] at mf
    subst p
    have ex : n.factorization 13=1 :=(Nat.pow_eq_self_iff (by decide : 1<13)).mp val
    exact out (by simp [side,ex])
  have forbid13 : Half n p≠13 :=by
    intro eq
    have val : X n p=25 :=by omega
    rw [val,show Nat.minFac 25=5 by decide +kernel] at mf
    exact (mem_sdiff.mp op).2 (by simp [←mf])
  unfold side at hit
  split at hit <;> simp [forbid7,forbid13] at hit

#print axioms path
#print axioms live
end UnitaryResearch.SemiprimeRootPath
