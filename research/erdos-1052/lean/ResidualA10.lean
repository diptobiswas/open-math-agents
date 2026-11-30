import ResidualChecker
/-! Unrestricted binary exponent 10. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 11 14 [(5,2),(41,1)] [(3,(.branch 9 21 [(5,2),(41,1)] [(7,(.branch 6 19 [(5,2),(41,1)] [(11,(.branch 4 17 [(5,2),(41,1)] [(13,(.branch 3 22 [(5,2),(41,1)] [(19,(.slots 1 [(5,3),(41,1)]))]))])),(13,(.branch 5 22 [(5,2),(41,1)] [(19,(.branch 3 20 [(5,3),(41,1)] []))]))])),(11,(.branch 7 20 [(5,2),(41,1)] [(13,(.branch 6 19 [(5,2),(7,1),(41,1)] [])),(19,(.branch 5 20 [(5,3),(41,1)] []))])),(13,(.branch 8 20 [(5,2),(7,1),(41,1)] [(19,(.branch 6 20 [(5,3),(7,1),(41,1)] []))])),(19,(.branch 7 20 [(5,3),(41,1)] []))])),(7,(.branch 8 12 [(5,2),(41,1)] [(9,(.branch 7 12 [(5,3),(41,1)] [(11,(.branch 5 12 [(5,3),(41,1)] []))])),(11,(.branch 6 12 [(3,1),(5,2),(41,1)] []))])),(9,(.branch 10 14 [(5,3),(41,1)] [(11,(.branch 8 13 [(5,3),(41,1)] [])),(13,(.branch 9 14 [(5,3),(7,1),(41,1)] []))])),(11,(.branch 9 12 [(3,1),(5,2),(41,1)] [])),(13,(.branch 10 14 [(5,2),(7,1),(41,1)] []))])

private theorem checked : check 7 plan (2^(10+1)) (2^10+1) 3 2 (2^10) []=true := by decide +kernel

theorem a10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=10) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a10
end UnitaryResearch.UnrestrictedBinary
