import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem falseRow2 : ∀i : Fin 57, Row false (200+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
