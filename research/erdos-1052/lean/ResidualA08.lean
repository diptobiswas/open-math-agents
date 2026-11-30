import ResidualChecker
/-! Unrestricted binary exponent 8. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 9 12 [(257,1)] [(3,(.branch 7 15 [(257,1)] [(5,(.branch 6 23 [(257,1)] [(7,(.branch 3 24 [(257,1)] [(13,(.branch 2 130 [(257,1)] [(109,(.slots 1 [(11,1),(257,1)])),(121,(.slots 1 [(61,1),(257,1)]))])),(19,(.branch 1 20 [(257,1)] []))])),(13,(.branch 5 25 [(7,1),(257,1)] [(19,(.branch 3 20 [(7,1),(257,1)] []))])),(19,(.branch 4 20 [(257,1)] []))])),(7,(.branch 4 11 [(257,1)] [])),(11,(.branch 5 13 [(257,1)] [])),(13,(.branch 6 14 [(7,1),(257,1)] []))])),(5,(.branch 8 13 [(3,1),(257,1)] [(7,(.branch 5 10 [(3,1),(257,1)] [(9,(.branch 4 11 [(257,1)] []))])),(9,(.branch 7 15 [(257,1)] [(11,(.branch 5 13 [(257,1)] [])),(13,(.branch 6 14 [(7,1),(257,1)] []))])),(11,(.branch 6 12 [(3,2),(257,1)] []))])),(7,(.branch 6 9 [(257,1)] [])),(9,(.branch 8 11 [(5,1),(257,1)] [])),(11,(.branch 7 12 [(3,1),(257,1)] []))])

private theorem checked : check 7 plan (2^(8+1)) (2^8+1) 3 2 (2^8) []=true := by decide +kernel

theorem a8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=8) : False := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a8
end UnitaryResearch.UnrestrictedBinary
