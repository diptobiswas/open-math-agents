import ResidualChecker
/-! Unrestricted binary exponent 7. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 8 10 [(3,1),(43,1)] [(3,(.branch 6 13 [(43,1)] [(7,(.branch 3 8 [(43,1)] []))])),(5,(.branch 7 11 [(3,2),(43,1)] [(7,(.branch 4 8 [(3,2),(43,1)] [])),(9,(.branch 6 13 [(43,1)] []))])),(7,(.branch 5 8 [(3,1),(43,1)] [])),(9,(.branch 7 10 [(5,1),(43,1)] []))])

private theorem checked : check 5 plan (2^(7+1)) (2^7+1) 3 2 (2^7) []=true := by decide +kernel

theorem a7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=7) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a7
end UnitaryResearch.UnrestrictedBinary
