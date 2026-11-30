import SemiprimeIntegerDecision
import SemiprimeSmallRootCertificate
/-! A closed list of possible starting primes and the exact finite
search from each of them. All checks use kernel reduction. -/
namespace UnitaryResearch.SemiprimePathTable
open Nat Finset UnitaryResearch.SemiprimePathChecker
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def limit (short : Bool) :=if short then 2048 else 256
def target (short : Bool) : ℚ:=if short then 65/64 else 35/32
def extra (short : Bool) : List ℕ:=if short then
  [2137,2341,2473,2557,2593,2797,2857,2917,3061,3217,3253,3313,3517,3733,4021,4057,4273,5113,6121,12241,24481]
  else [277,313,397,421,457]
def Inside (short : Bool) (p : ℕ) :=p≤limit short ∨ p∈extra short
instance (s : Bool) (p : ℕ) : Decidable (Inside s p) :=by unfold Inside;infer_instance

def numerator (s : Bool) : ℕ:=if s then 65 else 35
def denominator (s : Bool) : ℕ:=if s then 64 else 32

def Row (s : Bool) (p : ℕ) :=viable p=true →
  SemiprimeIntegerPath.quick (numerator s) (denominator s) 5 p 1 1=true ∧
  (weak p=true → predecessor p≤5 ∨ Inside s (predecessor p))
instance (s : Bool) (p : ℕ) : Decidable (Row s p) :=by unfold Row;infer_instance
def rangeTest (s : Bool) (lo : ℕ) : ℕ→Bool
  | 0 => true
  | k+1 => decide (Row s (lo+k)) && rangeTest s lo k
theorem fromRange {s lo k} (pass : rangeTest s lo k=true) (i : Fin k) : Row s (lo+i.val) :=by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [rangeTest,Bool.and_eq_true] at pass
    obtain ⟨last,rest⟩:=pass
    by_cases eq : i.val=k
    · rw [eq];exact of_decide_eq_true last
    · exact ih rest ⟨i.val,by have :=i.isLt;omega⟩
#print axioms fromRange
end UnitaryResearch.SemiprimePathTable
