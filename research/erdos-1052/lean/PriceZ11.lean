import OddChainRules
/-! Exact chain weights for the indicated possible shared prime. -/
namespace UnitaryResearch.OddChainCases
open UnitaryResearch.OddChainRules UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem z11_no {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={11}) (s : decide (7∈withoutThree n)=false) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) false s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z11_yes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={11}) (s : decide (7∈withoutThree n)=true) : False :=
  OddChainRules.contradiction (K:=140) (V:=10) (J:=3) hn od hi only (by decide) true s [(43,6204/5977),(25,3666/3475),(13,3948/3475),(7,4512/3475)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={11}) : False := by
  cases hs : decide (7∈withoutThree n) with
  | false => exact z11_no hn od hi only hs
  | true => exact z11_yes hn od hi only hs
#print axioms z11
end UnitaryResearch.OddChainCases
