import PureExponent
import ComponentClassification
import ConflictPairs
/-! Exact classification when the cofactor has at most one distinct prime
divisor, with no restriction on its multiplicity. -/
namespace UnitaryResearch.CofactorOne
open Finset Nat UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.SplitModel
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

theorem supplier {n p r : ℕ} (hp : p∈O n) (pr : r.Prime) (r2 : r≠2) (div : r∣1+X n p) : r∣cof n := by
  have term:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^_*oddShift n p=_ at term
  have d := (pr.dvd_mul.mp (term ▸ div)).resolve_left (fun f => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow f)))
  exact d.trans (dvd_prod_of_mem (oddShift n) hp)

theorem single {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : (cof n).primeFactors.card≤1) : Single n := by
  intro p hp u hu r pr r2 dp du
  by_contra diff
  have sh:=ConflictPairs.shared_of_pair hn hp hu diff pr r2 dp du
  have base := (mem_filter.mp sh).1
  have rd : r∣cof n := by
    by_cases pn : p=2
    · exact supplier (mem_erase.mpr ⟨fun z => diff (pn.trans z.symm),hu⟩) pr r2 du
    · exact supplier (mem_erase.mpr ⟨pn,hp⟩) pr r2 dp
  have rf := Nat.mem_primeFactors.mpr ⟨pr,rd,(positive n).ne'⟩
  have one : oddShift n r=1 := by
    by_contra no
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd no
    have in_cof := qd.trans (dvd_prod_of_mem (oddShift n) base)
    have qf := Nat.mem_primeFactors.mpr ⟨qp,in_cof,(positive n).ne'⟩
    have same : q=r := card_le_one.mp cap q qf r rf
    subst q
    have shifted := qd.trans (Nat.ordCompl_dvd (1+X n r) 2)
    have exp:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase base)
    have pow : r∣X n r := dvd_pow_self r (by omega)
    exact pr.not_dvd_one ((Nat.dvd_add_left pow).mp shifted)
  have pure : r∈CofactorBalance.pure n := mem_sdiff.mpr ⟨base,fun hit => (mem_filter.mp hit).2 one⟩
  have e:=PureExponent.of_mem pure
  have ge:=twice hn sh
  omega

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : (cof n).primeFactors.card≤1) : n=6 ∨ n=60 := by
  rcases ComponentClassification.classify hn (single hn cap) with six|sixty|last
  · exact Or.inl six
  · exact Or.inr sixty
  · subst n
    exact (by decide +kernel : ¬(cof 87360).primeFactors.card≤1) cap |>.elim

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (cof n).primeFactors.card≤1) ↔ n=6 ∨ n=60 := by
  constructor
  · rintro ⟨hn,cap⟩;exact classify hn cap
  · rintro (rfl|rfl)
    · exact ⟨(ComponentClassification.iff.mpr (Or.inl rfl)).1,by decide +kernel⟩
    · exact ⟨(ComponentClassification.iff.mpr (Or.inr (Or.inl rfl))).1,by decide +kernel⟩
#print axioms iff
end UnitaryResearch.CofactorOne
