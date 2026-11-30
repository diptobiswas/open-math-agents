import SemiprimeSmallRootCertificate
import SemiprimeTwoRoots
/-! Exact support and gain certificates for small exceptional pairs.
All finite tests run inside the pinned Lean kernel. -/
namespace UnitaryResearch.SemiprimeSmallRootTable
open Nat Finset UnitaryResearch.CofactorSemiprimeClassification UnitaryResearch.CofactorSemiprimeProgression
open UnitaryResearch.SemiprimeCoreWidth UnitaryResearch.SemiprimeTwoSmallFactors
open UnitaryResearch.SemiprimeSmallRootCertificate
open UnitaryResearch.CofactorOneExceptionalShift (Four)
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def pairOK (p b : ℕ) :=Accept {p,b} (expanded {p,b} 3)
instance (p b : ℕ) : Decidable (pairOK p b) :=by unfold pairOK;infer_instance
def entry (b : ℕ) :=b.Prime → pairOK 7 b ∧ pairOK 19 b ∧ pairOK 31 b
instance (b : ℕ) : Decidable (entry b) :=by unfold entry;infer_instance
private theorem row0 : ∀i : Fin 100, entry (0+i.val) :=by decide +kernel
private theorem row1 : ∀i : Fin 100, entry (100+i.val) :=by decide +kernel
private theorem row2 : ∀i : Fin 100, entry (200+i.val) :=by decide +kernel
private theorem row3 : ∀i : Fin 100, entry (300+i.val) :=by decide +kernel
private theorem row4 : ∀i : Fin 100, entry (400+i.val) :=by decide +kernel
private theorem row5 : ∀i : Fin 100, entry (500+i.val) :=by decide +kernel
private theorem row6 : ∀i : Fin 100, entry (600+i.val) :=by decide +kernel
private theorem row7 : ∀i : Fin 100, entry (700+i.val) :=by decide +kernel
private theorem row8 : ∀i : Fin 100, entry (800+i.val) :=by decide +kernel
private theorem row9 : ∀i : Fin 100, entry (900+i.val) :=by decide +kernel
theorem table {b : ℕ} (big : b≤1000) : entry b :=by
  by_cases last : b=1000
  · subst b;decide +kernel
  let i : Fin 100:=⟨b%100,Nat.mod_lt _ (by decide)⟩
  let j:=b/100
  have eq : 100*j+i.val=b :=by dsimp [i,j];omega
  have range : j<10 :=by dsimp [j];omega
  rw [←eq]
  interval_cases j
  · exact row0 i
  · exact row1 i
  · exact row2 i
  · exact row3 i
  · exact row4 i
  · exact row5 i
  · exact row6 i
  · exact row7 i
  · exact row8 i
  · exact row9 i

theorem bounded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (cap : Cap n 1000) : Four n :=by
  by_cases high : 12≤n.factorization 2
  · by_cases small : Cap n 17
    · exact SemiprimeSupportCertificate.seventeen hn small
    unfold Cap at small;push Not at small
    obtain ⟨q,qo,qg,fail⟩:=small
    have qbad : q∈bad n :=mem_filter.mpr ⟨qo,fail⟩
    have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp qo).1)
    have odd:=Nat.odd_iff.mp (pr.odd_of_ne_two (ne_of_mem_erase (mem_sdiff.mp qo).1))
    obtain ⟨a,f⟩:=exact35 hn two high qbad (by have :=(info qo).2.2;omega)
    obtain ⟨p,pm,low⟩:=SemiprimeTwoRoots.small hn two high
    obtain ⟨choices,_⟩:=SemiprimeTwoRoots.possible hn a f pm low
    have existsB : ∃b∈bad n,bad n⊆{p,b} :=by
      by_cases more : ((bad n).erase p).Nonempty
      · obtain ⟨b,bm⟩:=more
        have ct:=card_erase_add_one pm
        have one : ((bad n).erase p).card≤1 :=by omega
        refine ⟨b,mem_of_mem_erase bm,fun z hz => ?_⟩
        by_cases e : z=p
        · simp [e]
        · have eb:=Finset.card_le_one.mp one z (mem_erase.mpr ⟨e,hz⟩) b bm
          simp [eb]
      · refine ⟨p,pm,fun z hz => ?_⟩
        by_cases e : z=p
        · simp [e]
        · exact (more ⟨z,mem_erase.mpr ⟨e,hz⟩⟩).elim
    obtain ⟨b,bm,roots⟩:=existsB
    have vb:=mem_filter.mp bm
    have bl : b≤1000 :=by by_contra! large;exact vb.2 (cap b vb.1 large)
    have bp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp vb.1).1)
    have tb:=table bl bp
    rcases choices with rfl|rfl|rfl
    · exact check hn roots tb.1
    · exact check hn roots tb.2.1
    · exact check hn roots tb.2.2
  · exact CofactorOneExceptionalShift.small hn (by omega)
#print axioms table
#print axioms bounded
end UnitaryResearch.SemiprimeSmallRootTable
