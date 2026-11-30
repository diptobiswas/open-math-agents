import CofactorTripleBudget
namespace UnitaryResearch.CofactorTripleFinite
open Nat Finset ArithmeticFunction UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorCapacity
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
def options (u w p : ℕ) := (List.range 91).filter (fun e => 0<e ∧ 1+p^e∣(6*u*w)^90)
def row (u w : ℕ) : Bool := (options u w 3).all (fun x => (options u w u).all (fun y => (options u w w).all (fun z =>
  decide (shifted 3 x*shifted u y*shifted w z∣3^x*u^y*w^z →
    4+x+y+z≤9+Ω (shifted 3 x)+Ω (shifted u y)+Ω (shifted w z)))))
def us : List ℕ := [5,7,11,13,17,19,23]
def accepted (u : ℕ) : Bool := ((List.range 181).filter (fun w => u<w ∧ Nat.Prime w)).all (row u)
private theorem all5 : accepted 5=true := by decide +kernel
private theorem all7 : accepted 7=true := by decide +kernel
private theorem all11 : accepted 11=true := by decide +kernel
private theorem all13 : accepted 13=true := by decide +kernel
private theorem all17 : accepted 17=true := by decide +kernel
private theorem all19 : accepted 19=true := by decide +kernel
private theorem all23 : accepted 23=true := by decide +kernel
theorem bound {n u w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : u∈us) (b : u<w)
    (S : (cof n).primeFactors={3,u,w}) (small : w<181) : n.primeFactors.card≤9 := by
  have a : 3<u := by have :=(show ∀x∈us,3<x by decide +kernel) u h;omega
  have mw : w∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
  have mu : u∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_self ..)
  have m3 : 3∈(cof n).primeFactors := S ▸ mem_insert_self ..
  have crit : accepted u=true := by
    simp only [us,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact all5 | exact all7 | exact all11 | exact all13 | exact all17 | exact all19 | exact all23
  have r:=List.all_eq_true.mp crit w (List.mem_filter.mpr ⟨List.mem_range.mpr small,decide_eq_true ⟨b,Nat.prime_of_mem_primeFactors mw⟩⟩)
  have loc {p : ℕ} (hp : p∈(cof n).primeFactors) := CofactorTripleBudget.localShift hn a b S small hp
  have v1:=List.all_eq_true.mp r _ (loc m3)
  have v2:=List.all_eq_true.mp v1 _ (loc mu)
  have v3:=List.all_eq_true.mp v2 _ (loc mw)
  have pr q (hq : q∈(cof n).primeFactors) : q.Prime ∧ q≠2 := ⟨Nat.prime_of_mem_primeFactors hq,ne_of_mem_erase (CofactorPairModel.base hn hq)⟩
  obtain ⟨dv,ct⟩:=CofactorCatalog.counts hn (cof n).primeFactors pr m3 (Subset.rfl)
  simp [S,used,mass,show 3≠u by omega,show 3≠w by omega,show u≠w by omega] at dv ct
  have cap:=of_decide_eq_true v3 (by simpa only [Nat.mul_assoc] using dv)
  have cost (x : ℕ) : (if n.factorization x=0 then 0 else 1)≤1 := by split <;> omega
  have c3:=cost 3;have cu:=cost u;have cw:=cost w
  omega
#print axioms bound
end UnitaryResearch.CofactorTripleFinite
