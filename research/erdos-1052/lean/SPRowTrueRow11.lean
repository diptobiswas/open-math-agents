import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem trueRow11 : ∀i : Fin 100, Row true (1100+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
