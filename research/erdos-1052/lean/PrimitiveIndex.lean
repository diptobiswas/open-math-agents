import CofactorTwo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
/-! Exceptional primes of a cyclotomic value must be the largest prime
in the index. Their residue order determines the prime-free part of the index. -/
namespace UnitaryResearch.PrimitiveIndex
open Nat Polynomial Finset
set_option maxHeartbeats 2000000
noncomputable def val (b j : ℕ) := ((cyclotomic j ℤ).eval (b:ℤ)).natAbs
theorem cast_val {b : ℕ} (bg : 2≤b) (j : ℕ) : (val b j:ℤ)=(cyclotomic j ℤ).eval (b:ℤ) :=
  (Int.natCast_natAbs _).trans (abs_of_nonneg ((cyclotomic_pos' j (by exact_mod_cast (show 1<b by omega)) : 0<(cyclotomic j ℤ).eval (b:ℤ)).le))
theorem root {b j q : ℕ} (bg : 2≤b) (dv : q∣val b j) :
    (cyclotomic j (ZMod q)).IsRoot (b:ZMod q) := by
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  have ee : (val b j:ZMod q)=(cyclotomic j (ZMod q)).eval (b:ZMod q) := by
    rw [←Int.cast_natCast (val b j),cast_val bg,←map_cyclotomic_int j (ZMod q)]
    simpa only [Int.cast_natCast,Int.cast_id,Int.coe_castRingHom] using
      (eval_intCast_map (Int.castRingHom (ZMod q)) (cyclotomic j ℤ) (b:ℤ)).symm
  change (cyclotomic j (ZMod q)).eval (b:ZMod q)=0
  exact ee.symm.trans z
theorem order {b j q : ℕ} (bg : 2≤b) (jp : 0<j) (qp : q.Prime) (dv : q∣val b j) :
    orderOf (b:ZMod q)=ordCompl[q] j ∧ ordCompl[q] j∣q-1 := by
  letI : Fact q.Prime := ⟨qp⟩
  let m:=ordCompl[q] j
  have mp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd j q) jp
  letI : NeZero (m:ZMod q) := ⟨fun z => Nat.not_dvd_ordCompl qp jp.ne' ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  have rt:=root bg dv
  have eq : q^(j.factorization q)*m=j := Nat.ordProj_mul_ordCompl_eq_self j q
  rw [←eq] at rt
  have prim:=(isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m:=m) (p:=q) (k:=j.factorization q)).mp rt
  have nz : (b:ZMod q)≠0 := by intro z;have h:=prim.pow_eq_one;rw [z,zero_pow mp.ne'] at h;exact zero_ne_one h
  exact ⟨prim.eq_orderOf.symm,by change m∣q-1;rw [prim.eq_orderOf];exact ZMod.orderOf_dvd_card_sub_one nz⟩
theorem largest {b j q r : ℕ} (bg : 2≤b) (jp : 0<j) (qp : q.Prime) (dv : q∣val b j)
    (rp : r.Prime) (rd : r∣j) : r≤q := by
  by_cases eq : r=q
  · omega
  · have m:=Nat.dvd_ordCompl_of_dvd_not_dvd (p:=q) rd (fun d => eq ((Nat.prime_dvd_prime_iff_eq qp rp).mp d).symm)
    have h:=Nat.le_of_dvd (show 0<q-1 by have :=qp.two_le;omega) (m.trans (order bg jp qp dv).2)
    omega

theorem gap {b j q : ℕ} (bg : 3≤b) (jg : 2≤j) (qp : q.Prime) (qd : q∣j) : q<val b j := by
  have lo:=sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=b) (show 1<j by omega) (by omega)
  have phi:=Nat.le_of_dvd (Nat.totient_pos.mpr (show 0<j by omega)) (Nat.totient_dvd_of_dvd qd)
  rw [Nat.totient_prime qp] at phi
  have init := (q-1).lt_two_pow_self
  have a : 2^(q-1)≤2^j.totient := Nat.pow_le_pow_right (by decide) phi
  have c : 2^j.totient≤(b-1)^j.totient := Nat.pow_le_pow_left (by omega) _
  change q<((cyclotomic j ℤ).eval (b:ℤ)).natAbs
  have :=qp.two_le
  omega
#print axioms order
#print axioms gap
end UnitaryResearch.PrimitiveIndex
