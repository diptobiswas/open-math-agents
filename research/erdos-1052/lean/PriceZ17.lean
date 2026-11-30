import OddChainRules
/-! Exact chain weights for the indicated possible shared prime. -/
namespace UnitaryResearch.OddChainCases
open UnitaryResearch.OddChainRules UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem z17_no {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={17}) (s : decide (7∈withoutThree n)=false) : False :=
  OddChainRules.contradiction (K:=32) (V:=8) (J:=2) hn od hi only (by decide) false s []
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z17_yes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={17}) (s : decide (7∈withoutThree n)=true) : False :=
  OddChainRules.contradiction (K:=80) (V:=10) (J:=2) hn od hi only (by decide) true s [(25,2106/1975),(13,2268/1975),(7,2592/1975)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem z17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={17}) : False := by
  cases hs : decide (7∈withoutThree n) with
  | false => exact z17_no hn od hi only hs
  | true => exact z17_yes hn od hi only hs
#print axioms z17
end UnitaryResearch.OddChainCases
