import ResidualChecker
/-! Unrestricted binary exponent 5. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 6 9 [(3,1),(11,1)] [(3,(.branch 4 10 [(11,1)] [(7,(.branch 1 8 [(11,1)] []))])),(5,(.branch 5 10 [(3,2),(11,1)] [(7,(.branch 2 8 [(3,2),(11,1)] [])),(9,(.branch 4 10 [(11,1)] []))])),(7,(.branch 3 8 [(3,1),(11,1)] []))])

private theorem checked : check 4 plan (2^(5+1)) (2^5+1) 3 2 (2^5) []=true := by decide +kernel

theorem a5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=5) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a5
end UnitaryResearch.UnrestrictedBinary
