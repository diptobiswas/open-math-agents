import CyclotomicCounts
/-! For any even base b>1, the cyclotomic value at every doubled odd
squarefree index is b+1 modulo 2b. -/
namespace UnitaryResearch.EvenCyclotomic
open Polynomial Finset UnitaryResearch.SquarefreeCyclotomic
set_option maxHeartbeats 1900000
noncomputable def block (b : ℕ) (S : Finset ℕ) := ((cyclotomic (2*d S) ℤ).eval (b:ℤ)).natAbs

theorem cast_block {b : ℕ} (large : 2≤b) (S : Finset ℕ) (m : ℕ) :
    (block b S:ZMod m)=(cyclotomic (2*d S) (ZMod m)).eval (b:ZMod m) := by
  have val : (block b S:ℤ)=(cyclotomic (2*d S) ℤ).eval (b:ℤ) :=
    (Int.natCast_natAbs _).trans (abs_of_nonneg ((cyclotomic_pos' _ (by exact_mod_cast (show 1<b by omega)) : 0<(cyclotomic (2*d S) ℤ).eval (b:ℤ)).le))
  rw [←Int.cast_natCast (block b S),val,←map_cyclotomic_int (2*d S) (ZMod m)]
  simpa only [Int.cast_natCast,Int.cast_id,Int.coe_castRingHom] using
    (eval_intCast_map (Int.castRingHom (ZMod m)) (cyclotomic (2*d S) ℤ) (b:ℤ)).symm

theorem congruence {b : ℕ} (even : Even b) {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) :
    (cyclotomic (2*d S) (ZMod (2*b))).eval (b:ZMod (2*b))=(b:ZMod (2*b))+1 := by
  let B:=ZMod (2*b)
  have z : (2:B)*(b:B)=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (2*b) (2*b)).mpr (dvd_refl _)
  have sq : (b:B)^2=0 := by
    have dv : 2*b∣b^2 := by rw [pow_two]; exact mul_dvd_mul_right (even_iff_two_dvd.mp even) b
    exact_mod_cast (ZMod.natCast_eq_zero_iff (b^2) (2*b)).mpr dv
  have inverse : ((b:B)+1)*((b:B)+1)=1 := by linear_combination sq+z
  induction S using Finset.induction_on with
  | empty => simp [d,cyclotomic_two]
  | @insert p S fresh ih =>
    have rest x (hx : x∈S) := good x (mem_insert_of_mem hx)
    obtain ⟨pp,pn⟩ := good p (mem_insert_self ..)
    have cop : ¬p∣2*d S := fun h => (pp.dvd_mul.mp h).elim
      (fun t => pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp t))
      (fun t => fresh (factors rest ▸ Nat.mem_primeFactors.mpr ⟨pp,t,(positive rest).ne'⟩))
    have eq := congrArg (fun f : B[X] => f.eval (b:B)) (cyclotomic_expand_eq_cyclotomic_mul pp cop B)
    change (expand B p (cyclotomic (2*d S) B)).eval (b:B)=_ at eq
    rw [expand_eval,eval_mul,ih rest] at eq
    have power : (b:B)^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le pp.two_le
      rw [hk,pow_add,sq,zero_mul]
    rw [power,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero B (by have := positive rest; omega)] at eq
    have idx : 2*d (insert p S)=2*d S*p := by unfold d; rw [prod_insert fresh]; ring
    rw [idx]
    let v:=(cyclotomic (2*d S*p) B).eval (b:B)
    change v=(b:B)+1
    change 1=v*((b:B)+1) at eq
    calc
      v=v*(((b:B)+1)*((b:B)+1)) := by rw [inverse,mul_one]
      _=(v*((b:B)+1))*((b:B)+1) := (mul_assoc ..).symm
      _=_ := by rw [←eq,one_mul]

theorem not_one {b : ℕ} (large : 2≤b) (ev : Even b) {S : Finset ℕ} (good : ∀ p∈S,p.Prime ∧ p≠2) :
    ∃ p∈(block b S).primeFactors,p%(2*b)≠1 := by
  by_contra! none
  have h := (cast_block large S (2*b)).trans (congruence ev good)
  have nonzero : block b S≠0 := by
    unfold block
    apply Int.natAbs_ne_zero.mpr
    exact (cyclotomic_pos' _ (show (1:ℤ)<b by omega)).ne'
  have eq := congrArg (fun t : ℕ => (t:ZMod (2*b))) (Nat.prod_primeFactors_pow_factorization nonzero)
  push_cast at eq
  have each p (hp : p∈(block b S).primeFactors) : (p:ZMod (2*b))^(block b S).factorization p=1 := by
    rw [←ZMod.natCast_mod p (2*b),none p hp,Nat.cast_one,one_pow]
  rw [prod_congr rfl each,prod_const_one,h] at eq
  have z : (b:ZMod (2*b))=0 := by linear_combination eq
  have bad := Nat.le_of_dvd (show 0<b by omega) ((ZMod.natCast_eq_zero_iff _ _).mp z)
  omega

#print axioms not_one
end UnitaryResearch.EvenCyclotomic
