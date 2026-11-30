import ResidualChecker
/-! Unrestricted binary exponent 2. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 3 6 [(5,1)] [(3,(.branch 1 6 [(5,1)] [])),(5,(.branch 2 6 [(3,1)] []))])

private theorem checked : check 4 plan (2^(2+1)) (2^2+1) 3 2 (2^2) [60]=true := by decide +kernel

theorem a2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=2) : n=60 := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a2
end UnitaryResearch.UnrestrictedBinary
