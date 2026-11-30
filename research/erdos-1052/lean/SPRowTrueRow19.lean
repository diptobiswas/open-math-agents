import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem trueRow19 : ∀i : Fin 100, Row true (1900+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
