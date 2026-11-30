import PrimitiveIndex
namespace UnitaryResearch.PrimitiveIndex
open Nat Polynomial Finset
set_option maxHeartbeats 2000000
theorem eval_dvd {b d j : ℕ} (bg : 2≤b) (dd : d∣j) (lt : d<j) :
    (b^d-1)*val b j∣b^j-1 := by
  have dv:=Polynomial.eval_dvd (x:=(b:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨dd,lt⟩))
  simp only [eval_mul,eval_sub,eval_X,eval_pow,eval_one,←cast_val bg] at dv
  have a : 1≤b^d := Nat.one_le_pow _ _ (by omega)
  have c : 1≤b^j := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast (show (((b^d-1)*val b j:ℕ):ℤ)∣((b^j-1:ℕ):ℤ) by push_cast [a,c];exact dv)

theorem multiplicity_odd {b j q : ℕ} (bg : 2≤b) (jp : 0<j) (qp : q.Prime) (qn : q≠2)
    (qd : q∣j) (dv : q∣val b j) : (val b j).factorization q≤1 := by
  letI : Fact q.Prime := ⟨qp⟩
  let k:=j.factorization q
  let m:=ordCompl[q] j
  have kp : 0<k := qp.factorization_pos_of_dvd jp.ne' qd
  let d:=q^(k-1)*m
  have dec : d*q=j := by
    have eq : q^k*m=j := Nat.ordProj_mul_ordCompl_eq_self j q
    have h : q^(k-1)*q=q^k := by rw [←pow_succ,show k-1+1=k by omega]
    calc d*q=q^(k-1)*q*m := by dsimp [d];ring
         _=j := by rw [h,eq]
  have dp : 0<d := by by_contra! no;rw [show d=0 by omega,zero_mul] at dec;omega
  have ds : d<j := by rw [←dec];nlinarith only [Nat.mul_le_mul_left d qp.two_le,dp]
  have big : 1<b^d := Nat.one_lt_pow dp.ne' (by omega)
  have bigj : 1<b^j := Nat.one_lt_pow jp.ne' (by omega)
  have ord:=order bg jp qp dv
  have power : (b:ZMod q)^d=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ord.1]
    exact dvd_mul_left ..
  have old : q∣b^d-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [show 1≤b^d by omega]
    rw [power,sub_self]
  have no : ¬q∣b^d := by intro h;have := Nat.dvd_sub h old;rw [show b^d-(b^d-1)=1 by omega] at this;exact qp.not_dvd_one this
  have lte:=padicValNat.pow_sub_pow (p:=q) (y:=1) (qp.odd_of_ne_two qn) big old no qp.ne_zero
  simp only [one_pow,←pow_mul,dec,←Nat.factorization_def _ qp,qp.factorization_self] at lte
  have vpos : 0<val b j := by have h:=sub_one_lt_natAbs_cyclotomic_eval (q:=b) (show 1<j by have := qp.two_le;omega) (by omega);exact lt_of_le_of_lt (Nat.zero_le _) h
  have inc:=(Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by omega) vpos.ne') (by omega : b^j-1≠0)).mpr (eval_dvd bg (dec ▸ dvd_mul_right ..) ds) q
  rw [Nat.factorization_mul (by omega) vpos.ne',Finsupp.add_apply] at inc
  omega

theorem multiplicity_two {b j : ℕ} (bg : 3≤b) (bo : Odd b) (jg : 3≤j) (dv : 2∣val b j) :
    (val b j).factorization 2≤1 := by
  have od:=order (by omega : 2≤b) (by omega : 0<j) Nat.prime_two dv
  have m : ordCompl[2] j=1 := Nat.eq_one_of_dvd_one od.2
  have eq:=Nat.ordProj_mul_ordCompl_eq_self j 2
  rw [m,mul_one] at eq
  change 2^(j.factorization 2)=j at eq
  cases h : j.factorization 2 with
  | zero => rw [h,pow_zero] at eq;omega
  | succ k =>
    cases k with
    | zero => rw [h] at eq;norm_num at eq;omega
    | succ t =>
      rw [h] at eq
      have ev:=congrArg (fun f : ℤ[X] => f.eval (b:ℤ)) (cyclotomic_prime_pow_eq_geom_sum (R:=ℤ) (n:=t+1) Nat.prime_two)
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,eval_add,eval_one,eval_pow,eval_X,eq,←cast_val (by omega : 2≤b)] at ev
      have term : val b j=1+(b^(2^t))^2 := by rw [pow_succ, pow_mul] at ev;exact_mod_cast ev
      have ob : Odd (b^(2^t)) := bo.pow
      obtain ⟨u,hu⟩:=ob
      have res : (val b j)%4=2 := by rw [term,hu];ring_nf;omega
      by_contra! hi
      have bad:=(Nat.prime_two.pow_dvd_iff_le_factorization (by intro z;rw [z] at res;contradiction)).mpr (show 2≤(val b j).factorization 2 by omega)
      change 4∣val b j at bad
      omega
#print axioms multiplicity_odd
#print axioms multiplicity_two
end UnitaryResearch.PrimitiveIndex
