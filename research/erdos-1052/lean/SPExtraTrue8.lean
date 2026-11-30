import SemiprimePathLimits
import Mathlib.Tactic.NormNum.Prime
/-! Forward gain and inverse closure for the few starts above the main intervals. -/
namespace UnitaryResearch.SemiprimePathTable
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
open UnitaryResearch.SemiprimeIntegerPath (quick stop)
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
theorem truePoint3061 : Row true 3061 :=by
  intro _
  constructor
  · change quick 65 64 5 3061 1 1=true
    have h : stop 65 64 1 1 3061 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 3061=6121 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inr (by decide))
theorem truePoint3217 : Row true 3217 :=by
  intro _
  constructor
  · change quick 65 64 5 3217 1 1=true
    have h : stop 65 64 1 1 3217 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 3217=7 :=by norm_num [predecessor]
    rw [f]
    exact Or.inr (Or.inl (by decide))
theorem truePoint3253 : Row true 3253 :=by
  intro _
  constructor
  · change quick 65 64 5 3253 1 1=true
    have h : stop 65 64 1 1 3253 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 3253=5 :=by norm_num [predecessor]
    rw [f]
    exact Or.inl (by decide)
theorem truePoint3313 : Row true 3313 :=by
  intro _
  constructor
  · change quick 65 64 5 3313 1 1=true
    have h : stop 65 64 1 1 3313 0=true :=by decide +kernel
    rw [quick,if_neg (by decide),if_neg (by decide),h,Bool.true_or]
  · intro w
    have f : predecessor 3313=5 :=by norm_num [predecessor]
    rw [f]
    exact Or.inl (by decide)
end UnitaryResearch.SemiprimePathTable
