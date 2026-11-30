import CoprimeChainDivisorSearch
import CoprimeChainLocalCover
/-! A fixed number of consecutive ordinary divisibility chains gives
finitely many representations and finitely many unitary perfect numbers. -/
namespace UnitaryResearch.CofactorDivisorChains
open Nat Finset
open UnitaryResearch.CoprimeChainSearch (State)
open UnitaryResearch.CoprimeChainLocalCover (Edge Represented Covered)
open UnitaryResearch.CofactorChainFiniteness (ordered)
set_option maxHeartbeats 1600000
theorem reached {N D k z : ℕ} (dp : 0<D) (h : Represented N D k z) :
    ∃t,CoprimeChainDivisorSearch.Reach ⟨N,D,1,k,1⟩ t ∧ t.used=z :=by
  obtain ⟨B,ct,ch,fl,so,cp,eq,rfl⟩:=h
  let f:=(N*CoprimeChainEndpointProduct.ends B).factorization
  have rep : CoprimeChainLocalCover.EndpointRepresentation N D k B.flatten.prod f :=
    ⟨B,ct,ch,fl,so,cp,eq,rfl,fun _ _ _ => le_rfl⟩
  obtain ⟨t,path,hit⟩:=CoprimeChainLocalCover.reaches dp rep
  exact ⟨t,CoprimeChainDivisorSearch.widen path,hit⟩
theorem finite {N D : ℕ} (dp : 0<D) (k : ℕ) :
    {z | Represented N D k z}.Finite :=by
  let s : State:=⟨N,D,1,k,1⟩
  exact ((CoprimeChainDivisorSearch.finite s).image State.used).subset (fun _ h => reached dp h)
theorem unitary (k : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Covered n k}.Finite :=by
  apply (finite (N:=2) (D:=1) (by decide) k).subset
  rintro n ⟨hn,B,ct,eq,ch⟩
  obtain ⟨fl,so,cp,prod,val⟩:=CoprimeChainLocalCover.facts hn
  exact ⟨B,ct,ch,eq ▸ fl,eq ▸ so,eq ▸ cp,eq ▸ prod,eq ▸ val⟩
theorem assigned_iff :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 ↔
    ∃k,∀n,Erdos1052.IsUnitaryPerfect n → Covered n k :=by
  constructor
  · intro h;obtain ⟨k,f,ok⟩:=CoprimeChainLocalCover.assigned_iff.mp h
    refine ⟨k,fun n hn => ?_⟩
    obtain ⟨B,ct,eq,ch,_⟩:=ok n hn
    exact ⟨B,ct,eq,ch⟩
  · rintro ⟨k,h⟩;apply Equivalence.assigned_iff_finite.mpr
    exact (unitary k).subset (fun n hn => ⟨hn,h n hn⟩)
#print axioms assigned_iff
#print axioms unitary
#print axioms finite
end UnitaryResearch.CofactorDivisorChains
