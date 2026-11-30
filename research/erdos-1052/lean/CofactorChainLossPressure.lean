import CoprimeChainUniformGap
/-! A proper selection of components on k consecutive chains has a
positive uniformly bounded-away-from-zero omitted reciprocal mass. -/
namespace UnitaryResearch.CofactorChainLossPressure
open Nat Finset
open UnitaryResearch.CoprimeChainLocalCover (Edge Represented)
open UnitaryResearch.CofactorChainFiniteness (ordered)
open UnitaryResearch.CoprimeChainCover (raised)
open UnitaryResearch.CoprimeChainLoss (loss)
set_option maxHeartbeats 1200000
def Pieces (k : ℕ) (L : List ℕ) :=∃B : List (List ℕ),B.length ≤ k ∧ B.flatten=L ∧ ∀J∈B,J.IsChain Edge
theorem pressure (k : ℕ) : ∃H : ℕ,0<H ∧ ∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    ∀L R : List ℕ,L.Sublist (ordered n) → (L++R).Perm (ordered n) → Pieces k L →
    R≠[] → (1:ℚ)/H ≤ loss R :=by
  obtain ⟨H,hp,ok⟩:=CoprimeChainUniformGap.mass k
  refine ⟨H,hp,?_⟩
  intro n hn L R sub perm parts nonempty
  obtain ⟨B,ct,eq,ch⟩:=parts
  obtain ⟨fl,so,cp,prod,_⟩:=CoprimeChainLocalCover.facts hn
  have pos (J : List ℕ) (min : ∀x∈J,2 ≤ x) : 0<J.prod :=by
    induction J with
    | nil => decide
    | cons x xs ih => exact Nat.mul_pos (by have :=min x (by simp);omega) (ih (fun z hz => min z (List.mem_cons_of_mem _ hz)))
  have lf (x) (hx : x∈L) :=fl x (sub.subset hx)
  have rp:=pos R (fun x hx => fl x ((perm.mem_iff).mp (List.mem_append_right _ hx)))
  have rep : Represented (raised L) L.prod k L.prod :=by
    refine ⟨B,ct,ch,eq ▸ lf,eq ▸ so.sublist sub,eq ▸ cp.sublist sub,?_,eq ▸ rfl⟩
    rw [eq];ring
  have v:=perm.prod_eq
  have w:=(perm.map (fun x : ℕ => 1+x)).prod_eq
  change raised (L++R)=raised (ordered n) at w
  rw [←v,←w] at prod
  have e : 2*L.prod*R.prod=raised L*raised R :=by
    simpa only [raised,List.prod_append,List.map_append,Nat.mul_assoc,one_mul] using prod
  exact ok _ _ (pos L lf) rep R nonempty rp e
#print axioms pressure
end UnitaryResearch.CofactorChainLossPressure
