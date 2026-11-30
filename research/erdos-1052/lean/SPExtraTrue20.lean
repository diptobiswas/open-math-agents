import SemiprimePathLimits
import Mathlib.Tactic.NormNum.Prime
/-! Forward gain and inverse closure for the few starts above the main intervals. -/
namespace UnitaryResearch.SemiprimePathTable
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
open UnitaryResearch.SemiprimeIntegerPath (quick stop)
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
theorem truePoint24481 : Row true 24481 :=by
  intro _
  constructor
  · change quick 65 64 5 24481 1 1=true
    have h : stop 65 64 1 1 24481 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 24481=11 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inl (by decide))
end UnitaryResearch.SemiprimePathTable
