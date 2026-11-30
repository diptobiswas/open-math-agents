import CofactorSemiprimeClassification
/-! Every odd part of p-1 above the bases 3 and 5 divides the odd
part of q-1 for a base q whose shifted component is not semiprime. -/
namespace UnitaryResearch.CofactorSemiprimeProgression
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
set_option maxHeartbeats 1300000
def core (p : ℕ) :=ordCompl[2] (p-1)
def Cap (n P : ℕ) :=∀p∈others n,P<p → (Half n p).Prime
theorem grow {n p : ℕ} (hp : p∈others n) : core p∣core (Half n p) :=by
  have op:=(mem_sdiff.mp hp).1
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase op)
  have g:=SemiprimeClosedCycles.sum_rule pr.pos (n.factorization p)
  obtain ⟨hg,row⟩:=routing op
  change 1+p^n.factorization p=2*Half n p at row
  have pre : (p-1)∣2*(Half n p-1) :=
    ⟨SemiprimeClosedCycles.geom p (n.factorization p),by omega⟩
  have d:=Nat.ordCompl_dvd_ordCompl_of_dvd pre 2
  have z : ordCompl[2] (2*(Half n p-1))=core (Half n p) :=Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two
  rw [z] at d;exact d
theorem progress {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈others n) :
    ∃q∈others n,core p∣core q ∧ ¬(Half n q).Prime :=by
  classical
  let T:=(others n).filter (fun q => core p∣core q)
  have pin : p∈T :=mem_filter.mpr ⟨hp,dvd_rfl⟩
  by_contra! no
  have stable q (hq : q∈T) : Half n q∈T :=by
    obtain ⟨qo,div⟩:=mem_filter.mp hq
    exact mem_filter.mpr ⟨sends_other hn qo (no q qo div),div.trans (grow qo)⟩
  have empty : T=∅ :=empty_of_stable (filter_subset ..) stable
  rw [empty] at pin;exact Finset.notMem_empty _ pin
theorem core_bound {n P p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : Cap n P) (hp : p∈others n) :
    core p≤P :=by
  obtain ⟨q,hq,d,bad⟩:=progress hn hp
  have qm:=(mem_sdiff.mp hq).1
  have pg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase qm)).two_le
  have pos : 0<core q :=Nat.ordCompl_pos 2 (by omega)
  have le:=Nat.le_of_dvd pos d
  have max:=Nat.ordCompl_le (q-1) 2
  have limit : q≤P :=by by_contra! big;exact bad (cap q hq big)
  change core q≤q-1 at max;omega
#print axioms progress
#print axioms core_bound
end UnitaryResearch.CofactorSemiprimeProgression
