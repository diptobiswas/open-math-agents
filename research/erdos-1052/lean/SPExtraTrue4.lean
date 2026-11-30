import SemiprimePathLimits
import Mathlib.Tactic.NormNum.Prime
/-! Forward gain and inverse closure for the few starts above the main intervals. -/
namespace UnitaryResearch.SemiprimePathTable
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
open UnitaryResearch.SemiprimeIntegerPath (quick stop)
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
theorem truePoint2593 : Row true 2593 :=by
  intro _
  constructor
  · change quick 65 64 5 2593 1 1=true
    decide +kernel
  · intro w
    have f : predecessor 2593=5 :=by norm_num [predecessor]
    rw [f]
    exact Or.inl (by decide)
theorem truePoint2797 : Row true 2797 :=by
  intro _
  constructor
  · change quick 65 64 5 2797 1 1=true
    have h : stop 65 64 1 1 2797 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 2797=7 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inl (by decide))
theorem truePoint2857 : Row true 2857 :=by
  intro _
  constructor
  · change quick 65 64 5 2857 1 1=true
    have h : stop 65 64 1 1 2857 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 2857=29 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inl (by decide))
theorem truePoint2917 : Row true 2917 :=by
  intro _
  constructor
  · change quick 65 64 5 2917 1 1=true
    have h : stop 65 64 1 1 2917 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 2917=19 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inl (by decide))
end UnitaryResearch.SemiprimePathTable
