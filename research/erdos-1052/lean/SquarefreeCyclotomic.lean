import PrimitiveEight
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Squarefree
/-! The value of the cyclotomic polynomial of index twice any odd squarefree
integer at two is three modulo eight. -/
namespace UnitaryResearch.SquarefreeCyclotomic
open Finset Polynomial
set_option maxHeartbeats 2000000

def d (S : Finset ℕ) := ∏ p∈S,p
noncomputable def layer (S : Finset ℕ) := ((cyclotomic (2*d S) ℤ).eval 2).natAbs

theorem positive {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) : 0<d S :=
  prod_pos (fun p hp => (good p hp).1.pos)
theorem factors {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) : (d S).primeFactors=S :=
  Nat.primeFactors_prod (fun p hp => (good p hp).1)
theorem odd {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) : Odd (d S) := by
  apply Nat.not_even_iff_odd.mp
  intro h
  obtain ⟨p,hp,dp⟩ := Nat.prime_two.prime.dvd_finsetProd_iff _ |>.mp (even_iff_two_dvd.mp h)
  exact (good p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (good p hp).1).mp dp).symm

theorem eval_three {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) :
    (cyclotomic (2*d S) (ZMod 8)).eval 2=3 := by
  induction S using Finset.induction_on with
  | empty => norm_num [d,cyclotomic_two]
  | @insert p S fresh ih =>
    have rest x (hx : x∈S) := good x (mem_insert_of_mem hx)
    have ⟨pp,pn⟩ := good p (mem_insert_self ..)
    have pg : 3≤p := by have := pp.two_le; omega
    have prev := ih rest
    have cop : ¬p∣2*d S := by
      intro h
      rcases pp.dvd_mul.mp h with t|t
      · exact pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp t)
      · exact fresh (factors rest ▸ Nat.mem_primeFactors.mpr ⟨pp,t,(positive rest).ne'⟩)
    have eq := congrArg (fun f : (ZMod 8)[X] => f.eval 2)
      (cyclotomic_expand_eq_cyclotomic_mul pp cop (ZMod 8))
    change (expand (ZMod 8) p (cyclotomic (2*d S) (ZMod 8))).eval 2=_ at eq
    rw [expand_eval,eval_mul,prev] at eq
    have two : (2:ZMod 8)^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le pg
      rw [hk,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
    rw [two,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero (ZMod 8) (by have := positive rest; omega)] at eq
    have index : 2*d (insert p S)=2*d S*p := by unfold d; rw [prod_insert fresh]; ring
    rw [index]
    let v := (cyclotomic (2*d S*p) (ZMod 8)).eval 2
    change v=3
    change 1=v*3 at eq
    calc
      v = v*(3*3) := by rw [show (3:ZMod 8)*3=1 by decide,mul_one]
      _ = (v*3)*3 := (mul_assoc ..).symm
      _ = 3 := by rw [←eq,one_mul]

theorem cast_eval (n m : ℕ) :
    (((cyclotomic n ℤ).eval 2:ℤ):ZMod m)=(cyclotomic n (ZMod m)).eval 2 := by
  rw [←map_cyclotomic_int n (ZMod m)]
  simpa only [Int.cast_ofNat,Int.cast_id,Int.coe_castRingHom] using (eval_intCast_map (Int.castRingHom (ZMod m)) (cyclotomic n ℤ) (2:ℤ)).symm

theorem layer_cast {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) (m : ℕ) :
    (layer S:ZMod m)=(cyclotomic (2*d S) (ZMod m)).eval 2 := by
  have pos : 0≤(cyclotomic (2*d S) ℤ).eval 2 := (cyclotomic_pos_and_nonneg (2*d S) (2:ℤ)).2 (by decide)
  have integ : (layer S:ℤ)=(cyclotomic (2*d S) ℤ).eval 2 := (Int.natCast_natAbs _).trans (abs_of_nonneg pos)
  rw [←cast_eval,←integ,Int.cast_natCast]

theorem residue {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) : layer S%8=3 := by
  have e := (layer_cast good 8).trans (eval_three good)
  simpa only [ZMod.val_natCast,show (3:ZMod 8).val=3 by decide] using congrArg ZMod.val e

#print axioms residue
end UnitaryResearch.SquarefreeCyclotomic
