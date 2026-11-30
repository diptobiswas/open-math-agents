import SemiprimeSupportBarrier
/-! Finite certificates for prime supports with bounded exceptional bases. -/
namespace UnitaryResearch.SemiprimeSupportCertificate
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression
set_option maxHeartbeats 1400000
theorem support {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : Cap n P)
    (F : Finset ℕ) (small : ∀p≤P,p.Prime → p≠2 → p∈F) (three : 3∈F) (five : 5∈F)
    (back : ∀q∈F,(2*q-1).minFac∈F) : O n⊆F :=by
  let T:=others n\F
  have sends p (hp : p∈T) : Half n p∈T :=by
    obtain ⟨po,out⟩:=mem_sdiff.mp hp
    have op:=(mem_sdiff.mp po).1
    have pf:=mem_of_mem_erase op
    have lower : P<p :=by
      by_contra! low;exact out (small p low (Nat.prime_of_mem_primeFactors pf) (ne_of_mem_erase op))
    have inside:=sends_other hn po (cap p po lower)
    refine mem_sdiff.mpr ⟨inside,fun hit => ?_⟩
    have eq : 2*Half n p-1=X n p :=by have :=(routing op).2;omega
    have join:=back _ hit
    rw [eq,value_min pf] at join;exact out join
  have empty : T=∅ :=empty_of_stable sdiff_subset sends
  intro p op
  by_contra no
  have po : p∈others n :=mem_sdiff.mpr ⟨op,by simp only [mem_insert,mem_singleton,not_or];exact ⟨fun e => no (e ▸ three),fun e => no (e ▸ five)⟩⟩
  have hit : p∈T :=mem_sdiff.mpr ⟨po,no⟩
  rw [empty] at hit;exact Finset.notMem_empty _ hit
def F17 : Finset ℕ:={3,5,7,11,13,17}
theorem seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : Cap n 17) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 :=by
  have small (p : ℕ) (le : p≤17) (pr : p.Prime) (ne : p≠2) : p∈F17 :=by
    interval_cases p <;> first | decide +kernel | contradiction
  have inc:=support hn cap F17 small (by decide) (by decide) (by decide +kernel)
  have sz:=card_le_card inc
  have six : F17.card=6 :=by decide
  have eq:=card_erase_add_one (ComponentModel.two hn)
  change (O n).card+1=n.primeFactors.card at eq
  by_cases four : 4≤n.primeFactors.card
  · exact Or.inr (Or.inr (Or.inr (OMA.Helpers.upq1052_main n hn four (by omega))))
  · have co : (CofactorBalance.cof n).primeFactors⊆O n :=fun q hq => CofactorPairModel.base hn hq
    exact CofactorTwo.classify hn (by have :=card_le_card co;omega)
#print axioms support
#print axioms seventeen
end UnitaryResearch.SemiprimeSupportCertificate
