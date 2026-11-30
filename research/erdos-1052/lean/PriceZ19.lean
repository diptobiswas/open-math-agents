import OddChainRules
/-! Exact chain weights for the indicated possible shared prime. -/
namespace UnitaryResearch.OddChainCases
open UnitaryResearch.OddChainRules UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem z19_no {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={19}) (s : decide (7∈withoutThree n)=false) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) false s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z19_yes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={19}) (s : decide (7∈withoutThree n)=true) : False :=
  OddChainRules.contradiction (K:=420) (V:=12) (J:=3) hn od hi only (by decide) true s [(73,31154/30587),(37,31996/30587),(25,104/99),(13,112/99),(7,128/99)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={19}) : False := by
  cases hs : decide (7∈withoutThree n) with
  | false => exact z19_no hn od hi only hs
  | true => exact z19_yes hn od hi only hs
#print axioms z19
end UnitaryResearch.OddChainCases
