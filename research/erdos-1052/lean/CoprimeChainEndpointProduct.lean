import CoprimeChainCover
/-! Normalized numerator of a divisibility block; telescoping leaves
only the endpoint in the denominator. Empty blocks cost one. -/
namespace UnitaryResearch.CoprimeChainEndpointProduct
open Nat
open UnitaryResearch.CoprimeChainCover (raised)
set_option maxHeartbeats 1000000
def cost (x : ℕ) : List ℕ→ℕ
  | [] => 1
  | y::ys => ((y+1)/x)*cost y ys
def lastAt (x : ℕ) : List ℕ→ℕ
  | [] => x
  | y::ys => lastAt y ys
def costs (B : List (List ℕ)) :=(B.map (cost 1)).prod
def ends (B : List (List ℕ)) :=(B.map (lastAt 1)).prod
def Divides (x y : ℕ) :=x∣y+1
theorem telescope (x : ℕ) (L : List ℕ) (c : (x::L).IsChain Divides) :
    cost x L*x*L.prod=raised L*lastAt x L :=by
  induction L generalizing x with
  | nil => simp [cost,lastAt,raised]
  | cons y ys ih =>
    have h:=List.isChain_cons_cons.mp c
    have d:=Nat.div_mul_cancel h.1
    change ((y+1)/x)*x=y+1 at d
    change (((y+1)/x)*cost y ys)*x*(y*ys.prod)=((1+y)*raised ys)*lastAt y ys
    calc _=(((y+1)/x)*x)*(cost y ys*y*ys.prod) :=by ring
         _=_ :=by rw [d,ih y h.2];ring
theorem total (B : List (List ℕ)) (c : ∀L∈B,L.IsChain Divides) :
    costs B*B.flatten.prod=raised B.flatten*ends B :=by
  induction B with
  | nil => simp [costs,ends,raised]
  | cons L B ih =>
    have ch : (1::L).IsChain Divides :=by
      cases L with
      | nil => simp
      | cons y ys => exact List.isChain_cons_cons.mpr ⟨one_dvd _,c _ (by simp)⟩
    have h:=telescope 1 L ch
    rw [mul_one] at h
    have t:=ih (fun J hj => c J (List.mem_cons_of_mem _ hj))
    have eq : raised (L++B.flatten)=raised L*raised B.flatten :=by simp [raised]
    simp only [costs,ends,List.map_cons,List.prod_cons,List.flatten_cons,List.prod_append,eq]
    change (cost 1 L*costs B)*(L.prod*B.flatten.prod)=(raised L*raised B.flatten)*(lastAt 1 L*ends B)
    calc _=(cost 1 L*L.prod)*(costs B*B.flatten.prod) :=by ring
         _=_ :=by rw [h,t];ring
theorem divides (B : List (List ℕ)) : ends B∣B.flatten.prod :=by
  have lastD (x : ℕ) (L : List ℕ) : lastAt x L∣x*L.prod :=by
    induction L generalizing x with
    | nil => simp [lastAt]
    | cons y ys ih => exact (ih y).trans (dvd_mul_left _ x)
  induction B with
  | nil => rfl
  | cons L B ih =>
    change lastAt 1 L*ends B∣(L++B.flatten).prod
    rw [List.prod_append]
    exact Nat.mul_dvd_mul (by simpa only [one_mul] using lastD 1 L) ih
#print axioms total
#print axioms divides
end UnitaryResearch.CoprimeChainEndpointProduct
