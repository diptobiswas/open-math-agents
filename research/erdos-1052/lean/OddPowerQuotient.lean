import CofactorOne
import OrderedLayerRules
/-! At an odd exponent bigger than one the quotient by p+1 is odd and
larger than the exponent. -/
namespace UnitaryResearch.OddPowerQuotient
open Nat Finset
set_option maxHeartbeats 1700000
theorem large {p e : ℕ} (pg : 3≤p) (eg : 2≤e) : (p+1)*e<p^e+1 := by
  induction e,eg using Nat.le_induction with
  | base => nlinarith only [Nat.zero_le ((p-3)*(p+1)),Nat.sub_add_cancel pg]
  | succ k hk ih =>
    rw [pow_succ]
    have base : 3≤p^k := pg.trans (Nat.le_self_pow (by omega) p)
    have more : p≤p^k := Nat.le_self_pow (by omega) p
    nlinarith only [ih,more,base,Nat.mul_le_mul_left (p^k) pg]
theorem odd {p e H : ℕ} (op : Odd p) (oe : Odd e) (eq : p^e+1=(p+1)*H) : Odd H := by
  have geom : (H:ℤ)=∑ i∈range e, (-(p:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(p:ℤ)≠0 by positivity)
    have s:=geom_sum_mul_neg (-(p:ℤ)) e
    rw [oe.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at s
    have cast : (p:ℤ)^e+1=(p+1)*H := by exact_mod_cast eq
    rw [s];linarith
  have m:=congrArg (fun v : ℤ => (v:ZMod 2)) geom
  push_cast at m
  have pm : (p:ZMod 2)=1 := by rw [←ZMod.natCast_mod p 2,Nat.odd_iff.mp op,Nat.cast_one]
  rw [pm,show (-1:ZMod 2)=1 by decide] at m
  simp only [one_pow,sum_const,card_range,nsmul_one] at m
  have vals:=congrArg ZMod.val m
  simp only [ZMod.val_natCast] at vals
  exact Nat.odd_iff.mpr (vals.trans (Nat.odd_iff.mp oe))

theorem shape {p q e i j : ℕ} (pp : p.Prime) (pn : p≠2) (qp : q.Prime) (qn : q≠2)
    (oe : Odd e) (eg : 2≤e) (eq : p^e+1=2^i*q^j) : p+1=2^i := by
  have pg : 3≤p := by have :=pp.two_le;omega
  obtain ⟨H,fac⟩ : p+1∣p^e+1 := by simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow p 1
  have oh:=odd (pp.odd_of_ne_two pn) oe fac
  have hd : H∣2^i*q^j := eq ▸ fac ▸ dvd_mul_left ..
  have cop : H.Coprime (2^i) := (Nat.coprime_two_right.mpr oh).pow_right _
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow qp).mp (cop.dvd_of_dvd_mul_left hd)
  have no : ¬q∣p+1 := by
    intro old
    have v:=OrderedLayerRules.valuation (u:=1) qp qn (by simpa only [pow_one] using old) oe
    simp only [one_mul,pow_one] at v
    rw [fac,Nat.factorization_mul (by positivity) oh.pos.ne',Finsupp.add_apply,hk,qp.factorization_pow,Finsupp.single_eq_same] at v
    have dv : H∣e := by rw [hk];apply (qp.pow_dvd_iff_le_factorization oe.pos.ne').mpr;omega
    have bound:=Nat.le_of_dvd oe.pos dv
    have growth:=large pg eg
    rw [fac] at growth
    exact growth.not_ge (Nat.mul_le_mul_left _ bound)
  have dv : p+1∣2^i := ((qp.coprime_iff_not_dvd.mpr no).symm.pow_right j).dvd_of_dvd_mul_right (eq ▸ fac ▸ dvd_mul_right ..)
  obtain ⟨t,_,et⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp dv
  have ev:=congrArg (fun v : ℕ => v.factorization 2) (fac.symm.trans eq)
  rw [Nat.factorization_mul (by positivity) oh.pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd oh.not_two_dvd_nat,add_zero,
    Nat.factorization_mul (by positivity) (pow_pos qp.pos _).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => qn ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp (Nat.prime_two.dvd_of_dvd_pow d)).symm),
    add_zero,et,Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow] at ev
  simp only [Finsupp.single_eq_same] at ev
  exact et.trans (congrArg (fun v : ℕ => 2^v) ev)
#print axioms shape
end UnitaryResearch.OddPowerQuotient
