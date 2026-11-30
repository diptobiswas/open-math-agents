import ResidualChecker
/-! Unrestricted binary exponent 9. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 10 13 [(3,3),(19,1)] [(5,(.branch 9 16 [(3,4),(19,1)] [(7,(.branch 6 13 [(3,4),(19,1)] [(11,(.branch 4 12 [(3,5),(19,1)] []))])),(11,(.branch 7 14 [(3,5),(19,1)] [(13,(.branch 6 14 [(3,5),(7,1),(19,1)] []))])),(13,(.branch 8 14 [(3,4),(7,1),(19,1)] []))])),(7,(.branch 7 11 [(3,3),(19,1)] [])),(11,(.branch 8 12 [(3,4),(19,1)] []))])

private theorem checked : check 5 plan (2^(9+1)) (2^9+1) 3 2 (2^9) []=true := by decide +kernel

theorem a9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=9) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a9
end UnitaryResearch.UnrestrictedBinary
