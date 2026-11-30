import SemiprimePathLimits
import Mathlib.Tactic.NormNum.Prime
/-! Forward gain and inverse closure for the few starts above the main intervals. -/
namespace UnitaryResearch.SemiprimePathTable
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
open UnitaryResearch.SemiprimeIntegerPath (quick stop)
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
theorem truePoint4273 : Row true 4273 :=by
  intro _
  constructor
  · change quick 65 64 5 4273 1 1=true
    have h : stop 65 64 1 1 4273 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 4273=5 :=by norm_num [predecessor]
    rw [f]
    exact Or.inl (by decide)
theorem truePoint5113 : Row true 5113 :=by
  intro _
  constructor
  · change quick 65 64 5 5113 1 1=true
    have h : stop 65 64 1 1 5113 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 5113=5 :=by norm_num [predecessor]
    rw [f]
    exact Or.inl (by decide)
theorem truePoint6121 : Row true 6121 :=by
  intro _
  constructor
  · change quick 65 64 5 6121 1 1=true
    have h : stop 65 64 1 1 6121 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 6121=12241 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inr (by decide))
theorem truePoint12241 : Row true 12241 :=by
  intro _
  constructor
  · change quick 65 64 5 12241 1 1=true
    have h : stop 65 64 1 1 12241 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 12241=24481 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inr (by decide))
end UnitaryResearch.SemiprimePathTable
