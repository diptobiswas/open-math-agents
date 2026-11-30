import ResidualChecker
/-! Unrestricted binary exponent 6. This certificate tests every possible odd part. -/
namespace UnitaryResearch.UnrestrictedBinary
open UnitaryResearch.ResidualState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def plan : Plan := (.branch 7 9 [(5,1),(13,1)] [(3,(.branch 5 11 [(5,1),(13,1)] [(5,(.branch 4 15 [(13,1)] [(7,(.branch 1 14 [(13,1)] [])),(13,(.branch 3 18 [(7,1)] []))])),(7,(.branch 2 8 [(5,1),(13,1)] []))])),(5,(.branch 6 10 [(3,1),(13,1)] [(7,(.branch 3 8 [(3,1),(13,1)] []))])),(7,(.branch 4 8 [(5,1),(13,1)] []))])

private theorem checked : check 6 plan (2^(6+1)) (2^6+1) 3 2 (2^6) [87360]=true := by decide +kernel

theorem a6 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=6) : n=87360 := by
  obtain ⟨st,eq⟩ := root hn ha
  have hit := sufficient st checked
  rw [eq] at hit
  simpa using hit

#print axioms a6
end UnitaryResearch.UnrestrictedBinary
