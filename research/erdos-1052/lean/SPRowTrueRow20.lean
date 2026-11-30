import SemiprimePathLimits
/-! Finite range of starting-prime certificates. -/
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem trueRow20 : ∀i : Fin 49, Row true (2000+i.val) :=fromRange (by decide +kernel)
end UnitaryResearch.SemiprimePathTable
