import ResidualChecker
/-! Unrestricted binary exponent 1. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 2 6 [(3,1)] [(5,(.branch 1 10 [(3,2)] []))])

private theorem checked : check 4 plan (2^(1+1)) (2^1+1) 3 2 (2^1) [6,90]=true := by decide +kernel

theorem a1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=1) : n=6 ∨ n=90 := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a1
end UnitaryResearch.UnrestrictedBinary
