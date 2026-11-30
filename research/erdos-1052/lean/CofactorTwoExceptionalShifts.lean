import CofactorTwoPathReduction
import SemiprimePathTable

/-! Classification of unitary perfect numbers with at most two exceptional
prime bases above five, of arbitrary size and exponent. -/
namespace UnitaryResearch.CofactorTwoExceptionalShifts
open UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.CofactorOneExceptionalShift (Four)

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2) : Four n :=
  CofactorTwoPathReduction.classify SemiprimePathTable.table hn two

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (bad n).card≤2) ↔ Four n :=
  CofactorTwoPathReduction.iff SemiprimePathTable.table

#print axioms iff
#print axioms classify
end UnitaryResearch.CofactorTwoExceptionalShifts
