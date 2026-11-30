import SemiprimeFinitePrices
/-! Pinned exact rational ceilings in each ternary band below 729. -/
namespace UnitaryResearch.SemiprimePriceTable
open Nat Finset UnitaryResearch.SemiprimeFinitePrices UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeOneEnvelope (group)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def rate (c : ℕ) : ℚ :=
  if c<9 then (if c=3 then 1083208 else 1000000)/1000000
  else if c<27 then (if c=9 then 1042225 else 1024927)/1000000
  else if c<81 then (if c=39 then 1009636 else 1003639)/1000000
  else if c<243 then (if c=105 then 1003624 else 1002697)/1000000
  else (if c=249 then 1001545 else 1001220)/1000000

theorem table : ∀i : Fin 121,cap (6*i.val+3) 8 1 ≤ rate (6*i.val+3) :=by decide +kernel

theorem shape {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c∈classes n) :
    c%6=3 ∧ 0<c :=by
  obtain ⟨u,hit,rfl⟩:=mem_image.mp hc
  have v:=data hn hit
  have div:=v.2.1
  have no : ¬2∣oddPart u :=Nat.not_dvd_ordCompl Nat.prime_two (by have :=v.2.2.2.2.1.two_le;omega)
  exact ⟨by omega,v.2.2.1⟩

theorem checked {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c∈classes n) (low : c<729) :
    group n c≤rate c :=by
  have ⟨modulus,pos⟩:=shape hn hc
  let i : Fin 121:=⟨c/6,by omega⟩
  have eq : 6*i.val+3=c :=by dsimp [i];omega
  exact (bound hn pos 8).trans (eq ▸ table i)

#print axioms checked
end UnitaryResearch.SemiprimePriceTable
