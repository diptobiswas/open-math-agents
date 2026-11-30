import OddChainRules
/-! Exact chain weights for the indicated possible shared prime. -/
namespace UnitaryResearch.OddChainCases
open UnitaryResearch.OddChainRules UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem z41_no {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={41}) (s : decide (7∈withoutThree n)=false) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) false s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z41_yes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={41}) (s : decide (7∈withoutThree n)=true) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) true s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={41}) : False := by
  cases hs : decide (7∈withoutThree n) with
  | false => exact z41_no hn od hi only hs
  | true => exact z41_yes hn od hi only hs
#print axioms z41
end UnitaryResearch.OddChainCases
