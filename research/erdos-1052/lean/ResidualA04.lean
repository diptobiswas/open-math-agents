import ResidualChecker
/-! Unrestricted binary exponent 4. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 5 7 [(17,1)] [(3,(.branch 3 7 [(17,1)] [(5,(.branch 2 10 [(17,1)] []))])),(5,(.branch 4 7 [(3,1),(17,1)] []))])

private theorem checked : check 4 plan (2^(4+1)) (2^4+1) 3 2 (2^4) []=true := by decide +kernel

theorem a4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=4) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a4
end UnitaryResearch.UnrestrictedBinary
