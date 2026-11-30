import CofactorWindowPrefix
/-! Rational certificates for the eight unbounded families. -/
namespace UnitaryResearch.CofactorWindowTables
open Nat Finset UnitaryResearch.CofactorWindow UnitaryResearch.CofactorWindowPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
def den (F : Finset ℕ) := (range 82).filter (fun d => d∣(∏p∈F,p)^4)
def pairGain (u : ℕ) : ℚ := max (ratio 3*ratio (u^2)) (ratio 9*ratio u)
def cert (F : Finset ℕ) (L : ℕ) (g : ℚ) := ∀ r∈range 120,test (den F) F L r g
instance (F : Finset ℕ) (L : ℕ) (g : ℚ) : Decidable (cert F L g) :=
  inferInstanceAs (Decidable (∀ r∈range 120,test (den F) F L r g))
theorem first : cert {3} 29 (ratio 3) := by decide +kernel
theorem second5 : cert {3,5} 181 (pairGain 5) := by decide +kernel
theorem second7 : cert {3,7} 181 (pairGain 7) := by decide +kernel
theorem second11 : cert {3,11} 181 (pairGain 11) := by decide +kernel
theorem second13 : cert {3,13} 181 (pairGain 13) := by decide +kernel
theorem second17 : cert {3,17} 181 (pairGain 17) := by decide +kernel
theorem second19 : cert {3,19} 181 (pairGain 19) := by decide +kernel
theorem second23 : cert {3,23} 181 (pairGain 23) := by decide +kernel
#print axioms first
#print axioms second7
end UnitaryResearch.CofactorWindowTables
