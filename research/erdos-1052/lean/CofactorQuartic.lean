import CofactorQuadratic
import Mathlib.NumberTheory.Primorial
/-! The logarithmic size of the number is bounded by a quartic polynomial
in the largest prime appearing in an odd shifted component. -/
namespace UnitaryResearch.CofactorQuartic
open Nat Finset UnitaryResearch.CofactorBalance UnitaryResearch.CofactorSmooth
set_option maxHeartbeats 1800000
theorem logarithm {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P)
    (small : ∀ q∈(cof n).primeFactors,q≤P) : Nat.log 2 (cof n)≤P^2 := by
  let e:=(P-1)/2
  have form : budget P=(primorial P)^e := by simp only [budget,primorial,e,Finset.prod_pow]
  have positiveB : 0<budget P := form ▸ pow_pos (primorial_pos _) _
  have powBound : (primorial P)^e≤2^(P^2) := by
    calc
      _≤(4^P)^e := Nat.pow_le_pow_left (primorial_le_four_pow P) _
      _=2^(P*(2*e)) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul];ring_nf
      _≤_ := Nat.pow_le_pow_right (by decide) (by rw [pow_two];apply Nat.mul_le_mul_left;dsimp [e];omega)
  have lower:=Nat.pow_log_le_self 2 (positive n).ne'
  have upper:=Nat.le_of_dvd positiveB (cofactor_dvd hn Pg small)
  rw [form] at upper
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (lower.trans (upper.trans powBound))
theorem bound {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P)
    (small : ∀ q∈(cof n).primeFactors,q≤P) :
    n≤2^(112*(P^2+3)^2+P^2+2) := by
  have h:=logarithm hn Pg small
  apply (CofactorQuadratic.value hn).trans
  gcongr
  decide
#print axioms bound
end UnitaryResearch.CofactorQuartic
