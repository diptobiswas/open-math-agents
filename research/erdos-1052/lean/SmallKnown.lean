import SmallBinary

/-! Check all three equality cases via the prime-power formula. -/
namespace UnitaryResearch.SmallKnown
open UnitaryResearch.PrimePowerBranch UnitaryResearch.SparseState UnitaryResearch.SmallBinary
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)

private theorem known {n : ℕ} (pos : 0<n)
    (e : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) : Erdos1052.IsUnitaryPerfect n := by
  have a := sum_udiv_eq_sum_proper_add pos.ne'
  rw [sum_udiv_eq_prod pos.ne',e] at a
  exact ⟨by omega,pos⟩

theorem known_thin {n : ℕ} (h : n=6 ∨ n=60 ∨ n=87360) : Thin n := by
  rcases h with rfl|rfl|rfl <;> constructor
  all_goals first | exact known (by decide) (by decide +kernel) | decide +kernel

#print axioms known_thin
end UnitaryResearch.SmallKnown
