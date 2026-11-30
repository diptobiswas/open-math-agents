import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem trueRow12 : ∀i : Fin 100, Row true (1200+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
