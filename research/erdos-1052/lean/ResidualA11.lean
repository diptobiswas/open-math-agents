import ResidualChecker
/-! Unrestricted binary exponent 11. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 12 15 [(3,1),(683,1)] [(3,(.branch 10 22 [(683,1)] [(7,(.branch 7 22 [(683,1)] [(13,(.branch 6 26 [(683,1)] [(19,(.branch 4 20 [(5,1),(683,1)] [])),(25,(.branch 5 26 [(683,1)] []))])),(19,(.branch 5 20 [(5,1),(683,1)] []))])),(13,(.branch 9 23 [(7,1),(683,1)] [(19,(.branch 7 20 [(5,1),(7,1),(683,1)] []))])),(19,(.branch 8 20 [(5,1),(683,1)] []))])),(5,(.branch 11 19 [(3,2),(683,1)] [(7,(.branch 8 18 [(3,2),(683,1)] [(9,(.branch 7 22 [(683,1)] [(13,(.branch 6 26 [(683,1)] []))])),(11,(.branch 6 16 [(3,3),(683,1)] [(13,(.branch 5 17 [(3,3),(683,1)] []))])),(13,(.branch 7 19 [(3,2),(683,1)] [(17,(.branch 6 18 [(3,4),(683,1)] []))])),(17,(.branch 7 18 [(3,4),(683,1)] []))])),(9,(.branch 10 22 [(683,1)] [(13,(.branch 9 23 [(7,1),(683,1)] []))])),(11,(.branch 9 18 [(3,3),(683,1)] [(13,(.branch 8 17 [(3,3),(7,1),(683,1)] [])),(17,(.branch 8 18 [(3,5),(683,1)] []))])),(13,(.branch 10 19 [(3,2),(7,1),(683,1)] [(17,(.branch 9 18 [(3,4),(7,1),(683,1)] []))])),(17,(.branch 10 18 [(3,4),(683,1)] []))])),(7,(.branch 9 13 [(3,1),(683,1)] [(9,(.branch 8 15 [(5,1),(683,1)] [(11,(.branch 6 12 [(5,1),(683,1)] [])),(13,(.branch 7 15 [(5,1),(683,1)] []))])),(11,(.branch 7 12 [(3,2),(683,1)] []))])),(9,(.branch 11 16 [(5,1),(683,1)] [(11,(.branch 9 15 [(5,1),(683,1)] [(13,(.branch 8 14 [(5,1),(7,1),(683,1)] []))])),(13,(.branch 10 15 [(5,1),(7,1),(683,1)] []))])),(11,(.branch 10 14 [(3,2),(683,1)] [(13,(.branch 9 14 [(3,2),(7,1),(683,1)] []))])),(13,(.branch 11 14 [(3,1),(7,1),(683,1)] []))])

private theorem checked : check 7 plan (2^(11+1)) (2^11+1) 3 2 (2^11) []=true := by decide +kernel

theorem a11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=11) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a11
end UnitaryResearch.UnrestrictedBinary
