import ResidualChecker
/-! Unrestricted binary exponent 3. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 4 6 [(3,2)] [(5,(.branch 3 6 [(3,3)] []))])

private theorem checked : check 3 plan (2^(3+1)) (2^3+1) 3 2 (2^3) []=true := by decide +kernel

theorem a3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=3) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a3
end UnitaryResearch.UnrestrictedBinary
