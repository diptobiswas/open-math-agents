import PrimitiveMultiplicity
/-! For an odd base at least three, every exponent e at least two has a
prime of exact order 2e dividing the shifted power. -/
namespace UnitaryResearch.PrimitiveIndex
open Nat Polynomial Finset
set_option maxHeartbeats 1900000
theorem primitive {b j : ℕ} (bg : 3≤b) (bo : Odd b) (jg : 3≤j) :
    ∃ q,q.Prime ∧ q∣val b j ∧ orderOf (b:ZMod q)=j := by
  by_contra! no
  have reg {q : ℕ} (qp : q.Prime) (dv : q∣val b j) : q∣j := by
    by_contra away
    have eq:=(order (by omega : 2≤b) (by omega : 0<j) qp dv).1
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd j qp).mpr (Or.inr away)] at eq
    exact no q qp dv eq
  have big:=sub_one_lt_natAbs_cyclotomic_eval (q:=b) (show 1<j by omega) (by omega)
  change b-1<val b j at big
  obtain ⟨q,qp,qd⟩:=Nat.exists_prime_and_dvd (show val b j≠1 by omega)
  have unique {r : ℕ} (rp : r.Prime) (rd : r∣val b j) : r=q := by
    exact le_antisymm (largest (by omega : 2≤b) (by omega) qp qd rp (reg rp rd))
      (largest (by omega : 2≤b) (by omega) rp rd qp (reg qp qd))
  have shape:=Nat.eq_prime_pow_of_unique_prime_dvd (show val b j≠0 by omega) unique
  have cap : (val b j).factorization q≤1 := by
    by_cases eq : q=2
    · subst q;exact multiplicity_two bg bo jg qd
    · exact multiplicity_odd (by omega) (by omega) qp eq (reg qp qd) qd
  have vp:=qp.factorization_pos_of_dvd (by omega) qd
  have vv := congrArg (fun z : ℕ => z.factorization q) shape
  rw [qp.factorization_pow,Finsupp.single_eq_same] at vv
  have eq:=(gap bg (by omega) qp (reg qp qd))
  rw [show (val b j).primeFactorsList.length=1 by omega,pow_one] at shape
  omega

theorem shift {b e : ℕ} (bg : 3≤b) (bo : Odd b) (eg : 2≤e) :
    ∃ q,q.Prime ∧ q∣b^e+1 ∧ orderOf (b:ZMod q)=2*e ∧ 2*e∣q-1 := by
  obtain ⟨q,qp,qd,ord⟩:=primitive bg bo (show 3≤2*e by omega)
  letI : Fact q.Prime := ⟨qp⟩
  have sqr : ((b:ZMod q)^e)^2=1 := by rw [←pow_mul,Nat.mul_comm e 2,←ord,pow_orderOf_eq_one]
  have neg := (sq_eq_one_iff.mp sqr).resolve_left (fun h => by
    have d:=orderOf_dvd_of_pow_eq_one h;rw [ord] at d;have :=Nat.le_of_dvd (show 0<e by omega) d;omega)
  have nz : (b:ZMod q)≠0 := by intro z;rw [z,zero_pow (by omega : e≠0)] at neg;simpa using neg
  refine ⟨q,qp,?_,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [neg,neg_add_cancel]
#print axioms shift
end UnitaryResearch.PrimitiveIndex
