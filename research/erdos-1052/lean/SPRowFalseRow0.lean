import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem falseRow0 : ∀i : Fin 100, Row false (0+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
