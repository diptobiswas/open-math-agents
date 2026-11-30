import SparseTable19
import SparseLow
import SmallKnown

/-! A uniform classification allowing arbitrarily many repeated odd primes. -/
namespace UnitaryResearch.SparseClassification
open UnitaryResearch.SparseState UnitaryResearch.SmallBinary UnitaryResearch.PrimePowerBranch

theorem classify {n : ℕ} :
    (Erdos1052.IsUnitaryPerfect n ∧ ∑ p ∈ repeatedOdd n, (1:ℚ)/p ≤ 1/10^13) ↔
      (n=6 ∨ n=60 ∨ n=87360) := by
  constructor
  · intro h
    change Thin n at h
    by_cases high : 50 ≤ n.factorization 2
    · exact (SparseTable.r0 ⟨h.1,high,h.2⟩ (start n)).elim
    · have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two_base h)
      exact SmallTable.below_fifty h _ rfl pos (by omega)
  · exact SmallKnown.known_thin

theorem finite_sparse :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∑ p ∈ repeatedOdd n, (1:ℚ)/p ≤ 1/10^13}.Finite := by
  refine (Set.toFinite ({6,60,87360} : Finset ℕ)).subset ?_
  intro n hn
  simpa only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using classify.mp hn

#print axioms classify
#print axioms finite_sparse
end UnitaryResearch.SparseClassification
