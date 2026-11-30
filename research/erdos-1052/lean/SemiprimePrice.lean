import SemiprimeCoreWidth
/-! Telescoping prices within one odd part and a geometric reciprocal
bound across odd parts separated by a factor of three. -/
namespace UnitaryResearch.SemiprimePrice
open Nat Finset
set_option maxHeartbeats 1600000
def price (u : ℕ) : ℚ :=1+1/(2*(u:ℚ)+1)
def room (u : ℕ) : ℚ :=1+1/(u:ℚ)
def budget (u : ℕ) : ℚ :=1/(2*(u:ℚ))
def Spread (b : ℕ) (U : Finset ℕ) :=∀u∈U,∀v∈U,u<v → b*u ≤ v
theorem room_anti {m u : ℕ} (mp : 0 < m) (h : m ≤ u) : room u ≤ room m :=by
  unfold room;gcongr
theorem step {u : ℕ} (up : 0<u) : price u*room (2*u)=room u :=by
  have uq : (0:ℚ)<u :=by exact_mod_cast up
  unfold price room;push_cast;field_simp;ring
theorem single (U : Finset ℕ) (m : ℕ) (mp : 0 < m) (lo : ∀u∈U,m ≤ u) (sp : Spread 2 U) :
    (∏u∈U,price u)  ≤  room m :=by
  induction U using Finset.strongInductionOn generalizing m with
  | _ U ih =>
    by_cases live : U.Nonempty
    · let u:=U.min' live
      have um : u∈U :=min'_mem ..
      have up:=mp.trans_le (lo u um)
      have lt v (h : v∈U.erase u) : u<v :=
        lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm
      have tail:=ih (U.erase u) (erase_ssubset um) (2*u) (by omega)
        (fun v hv => sp u um v (mem_of_mem_erase hv) (lt v hv))
        (fun a ha b hb => sp a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      rw [←mul_prod_erase U price um]
      exact (mul_le_mul_of_nonneg_left tail (by dsimp [price];positivity)).trans
        ((step up).le.trans (room_anti mp (lo u um)))
    · rw [not_nonempty_iff_eq_empty.mp live,prod_empty];unfold room;linarith only [show (0:ℚ) ≤ 1/(m:ℚ) by positivity]
theorem thirds (U : Finset ℕ) (m : ℕ) (mp : 0 < m) (lo : ∀u∈U,m ≤ u) (sp : Spread 3 U) :
    (∑u∈U,budget u)  ≤  3/(4*(m:ℚ)) :=by
  induction U using Finset.strongInductionOn generalizing m with
  | _ U ih =>
    by_cases live : U.Nonempty
    · let u:=U.min' live
      have um : u∈U :=min'_mem ..
      have up:=mp.trans_le (lo u um)
      have uq : (0:ℚ)<u :=by exact_mod_cast up
      have mq : (0:ℚ) < m :=by exact_mod_cast mp
      have lt v (h : v∈U.erase u) : u<v :=
        lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm
      have tail:=ih (U.erase u) (erase_ssubset um) (3*u) (by omega)
        (fun v hv => sp u um v (mem_of_mem_erase hv) (lt v hv))
        (fun a ha b hb => sp a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      rw [←add_sum_erase U budget um]
      have sum : budget u+3/(4*((3*u:ℕ):ℚ))=3/(4*(u:ℚ)) :=by unfold budget;push_cast;field_simp;ring
      apply (add_le_add_right tail (budget u)).trans
      rw [sum];gcongr;exact lo u um
    · rw [not_nonempty_iff_eq_empty.mp live,sum_empty];positivity
theorem product (U : Finset ℕ) :
    (1-∑u∈U,budget u)*(∏u∈U,(1+budget u))  ≤  1 :=by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U out ih =>
    rw [sum_insert out,prod_insert out]
    have pp : 0 ≤ ∏v∈U,(1+budget v) :=prod_nonneg (fun _ _ => by unfold budget;positivity)
    have sp : 0 ≤ ∑v∈U,budget v :=sum_nonneg (fun _ _ => by unfold budget;positivity)
    have up : 0 ≤ budget u :=by unfold budget;positivity
    have le : (1-(budget u+∑v∈U,budget v))*(1+budget u) ≤ 1-∑v∈U,budget v :=by
      nlinarith only [mul_nonneg sp up,sq_nonneg (budget u)]
    rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right le pp).trans ih
#print axioms single
#print axioms thirds
#print axioms product
end UnitaryResearch.SemiprimePrice
