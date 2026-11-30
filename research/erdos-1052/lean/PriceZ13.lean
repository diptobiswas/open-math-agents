import OddChainRules
/-! Exact chain weights for the indicated possible shared prime. -/
namespace UnitaryResearch.OddChainCases
open UnitaryResearch.OddChainRules UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem z13_no {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={13}) (s : decide (7∈withoutThree n)=false) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) false s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z13_yes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={13}) (s : decide (7∈withoutThree n)=true) : False :=
  OddChainRules.contradiction (K:=80) (V:=10) (J:=2) hn od hi only (by decide) true s [(7,648/553)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={13}) : False := by
  cases hs : decide (7∈withoutThree n) with
  | false => exact z13_no hn od hi only hs
  | true => exact z13_yes hn od hi only hs
#print axioms z13
end UnitaryResearch.OddChainCases
