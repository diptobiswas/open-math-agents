import CoprimeChainOrbit
/-! The sum of reciprocal losses along a chain is bounded by twice the
reciprocal of its first entry minus one. The estimate survives any fixed
number of consecutive chains, independent of their lengths. -/
namespace UnitaryResearch.CoprimeChainLoss
open Nat
set_option maxHeartbeats 1200000
def loss (L : List ℕ) : ℚ :=(L.map (fun x => 1/((x:ℚ)+1))).sum
def remain (L : List ℕ) : ℚ :=(L.map (fun x => (x:ℚ)/((x:ℚ)+1))).prod
theorem probability (L : List ℕ) : 1-loss L≤remain L ∧ 0≤remain L ∧ remain L≤1 :=by
  induction L with
  | nil => simp [loss,remain]
  | cons x xs ih =>
    let z:ℚ:=(x:ℚ)/((x:ℚ)+1)
    have zp : 0≤z :=by dsimp [z];positivity
    have zl : z≤1 :=by dsimp [z];apply (div_le_one (by positivity)).mpr;linarith
    have zs : z+1/((x:ℚ)+1)=1 :=by dsimp [z];field_simp
    change 1-(1/((x:ℚ)+1)+loss xs)≤z*remain xs ∧ 0≤z*remain xs ∧ z*remain xs≤1
    refine ⟨?_,mul_nonneg zp ih.2.1,(mul_le_mul zl ih.2.2 ih.2.1 (by norm_num)).trans_eq (one_mul _)⟩
    nlinarith only [ih.1,mul_nonneg (sub_nonneg.mpr zl) (sub_nonneg.mpr ih.2.2),zs]
theorem exact_num (L : List ℕ) : remain L*((L.map (fun x => (1+x))).prod:ℕ)=L.prod :=by
  induction L with
  | nil => simp [remain]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    change ((x:ℚ)/((x:ℚ)+1)*remain xs)*((1+(x:ℚ))*_)=_
    calc _=(((x:ℚ)/((x:ℚ)+1))*(1+x))*(remain xs*((xs.map (fun z => 1+z)).prod:ℕ)) :=by ring
         _=_ :=by rw [ih];field_simp;ring
theorem chain {R : ℕ→ℕ→Prop} (growth : ∀x y,R x y → 2*(x-1)≤y-1)
    (x : ℕ) (xs : List ℕ) (xp : 2≤x) (ch : (x::xs).IsChain R) :
    loss (x::xs)≤2/((x:ℚ)-1) :=by
  have xq : (0:ℚ)<(x:ℚ)-1 :=by exact_mod_cast (show (1:ℤ)<(x:ℤ) by omega) |> sub_pos.mpr
  have base : (1:ℚ)/((x:ℚ)+1)≤1/((x:ℚ)-1) :=one_div_le_one_div_of_le xq (by linarith)
  induction xs generalizing x with
  | nil => change (1:ℚ)/((x:ℚ)+1)+0≤_;linarith only [base,show (0:ℚ)≤1/((x:ℚ)-1) from (one_div_pos.mpr xq).le,show (2:ℚ)/((x:ℚ)-1)=1/((x:ℚ)-1)+1/((x:ℚ)-1) by ring]
  | cons y ys ih =>
    have h:=(List.isChain_cons_cons.mp ch)
    have g:=growth x y h.1
    have yp : 2≤y :=by omega
    have yq : (0:ℚ)<(y:ℚ)-1 :=sub_pos.mpr (by exact_mod_cast (show 1<y by omega))
    have ge : 2*((x:ℚ)-1)≤(y:ℚ)-1 :=by exact_mod_cast (show 2*((x:ℤ)-1)≤(y:ℤ)-1 by omega)
    have small : (2:ℚ)/((y:ℚ)-1)≤1/((x:ℚ)-1) :=(div_le_div_iff₀ yq xq).mpr (by linarith)
    have tail:=ih y yp h.2 yq (one_div_le_one_div_of_le yq (by linarith))
    change 1/((x:ℚ)+1)+loss (y::ys)≤_
    linarith only [base,tail,small,show (2:ℚ)/((x:ℚ)-1)=1/((x:ℚ)-1)+1/((x:ℚ)-1) by ring]
theorem pieces {R : ℕ→ℕ→Prop} (growth : ∀x y,R x y → 2*(x-1)≤y-1)
    {m : ℕ} (mp : 2 ≤ m) (B : List (List ℕ)) (ch : ∀L∈B,L.IsChain R)
    (floor : ∀x∈B.flatten,m≤x) : loss B.flatten≤B.length*(2/((m:ℚ)-1)) :=by
  induction B with
  | nil => simp [loss]
  | cons L Bs ih =>
    have all y (hy : y∈L) : m≤y :=floor y (List.mem_flatten.mpr ⟨L,by simp,hy⟩)
    have tail:=ih (fun A ha => ch A (List.mem_cons_of_mem _ ha))
      (fun y hy => floor y (by simp only [List.flatten_cons,List.mem_append];exact Or.inr hy))
    have mq : (0:ℚ)<(m:ℚ)-1 :=sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
    have head : loss L≤2/((m:ℚ)-1) :=by
      cases L with
      | nil => change (0:ℚ)≤_;positivity
      | cons x xs =>
        have le:=all x (by simp)
        exact (chain growth x xs (mp.trans le) (ch _ (by simp))).trans (div_le_div_of_nonneg_left (by norm_num) mq (by exact_mod_cast (show (m:ℤ)-1≤(x:ℤ)-1 by omega)))
    simp only [List.flatten_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have eq : loss (L++Bs.flatten)=loss L+loss Bs.flatten :=by simp [loss]
    rw [eq];linarith
#print axioms pieces
end UnitaryResearch.CoprimeChainLoss
