import BinaryLayers
import ConflictProgressions
/-! Each primitive layer at a prime two modulo three can supply a prime in
that residue class with odd exact valuation. -/
namespace UnitaryResearch.PrimitiveParity
open Nat Finset
set_option maxHeartbeats 1800000

theorem odd_factor {N : ℕ} (re : N%3=2) :
    ∃ p : ℕ,p.Prime ∧ p∣N ∧ p%3=2 ∧ Odd (N.factorization p) := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 3)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have skip : p%3≠0 := by
      intro zero
      have d := (dvd_of_mod_eq_zero zero).trans dvd
      have congr := Nat.mod_eq_zero_of_dvd d
      omega
    by_cases one : p%3=1
    · rw [←ZMod.natCast_mod p 3,one,Nat.cast_one,one_pow]
    · have rem : p%3=2 := by omega
      have ev := no p pp dvd rem
      rcases Nat.even_or_odd (N.factorization p) with ⟨k,hk⟩ | od
      · rw [←ZMod.natCast_mod p 3,rem,hk,←two_mul,pow_mul]
        change ((2:ZMod 3)^2)^k=1
        rw [show (2:ZMod 3)^2=1 by decide,one_pow]
      · exact (ev od).elim
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have impossible : (2:ℕ)=1 := by simpa only [Finset.prod_const_one,ZMod.val_natCast,re,ZMod.val_one] using val
  omega

theorem primitive_layer {r j : ℕ} (rp : r.Prime) (odd : Odd r) (large : 5≤r)
    (r3 : r%3=2) (pos : 0<j) :
    ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q%3=2 ∧ q∣2^(r^j)+1 ∧ Odd ((2^(r^j)+1).factorization q) ∧ orderOf (-(2:ZMod q))=r^j := by
  let k := r^(j-1)
  let x := 2^k
  have ke : r^j=k*r := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := odd.pow
  have ordLift : x+1∣x^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩ := ordLift
  have geom : (Q:ℤ)=∑ i∈range r, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum := geom_sum_mul_neg (-(x:ℤ)) r
    rw [odd.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^r+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum]
    linarith
  have x3 : (x:ZMod 3)=-1 := by
    dsimp [x]
    rw [Nat.cast_pow]
    change (2:ZMod 3)^k=-1
    rw [show (2:ZMod 3)=-1 by decide,ko.neg_pow,one_pow]
  have Q3 : Q%3=2 := by
    have mod3 := congrArg (fun v : ℤ => (v:ZMod 3)) geom
    push_cast at mod3
    rw [x3,neg_neg] at mod3
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at mod3
    have vals := congrArg ZMod.val mod3
    simpa only [ZMod.val_natCast,r3] using vals
  obtain ⟨q,qp,dq,modq,oddval⟩ := odd_factor Q3
  have facall : q∣x^r+1 := fac ▸ dvd_mul_of_dvd_right dq _
  have whole : q∣2^(r^j)+1 := by rw [ke,pow_mul];exact facall
  have qlarge : 5≤q := by
    have q2 : q≠2 := by
      intro same
      subst q
      have even : Even (2^(r^j)+1) := even_iff_two_dvd.mpr whole
      have modpow := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (pow_ne_zero j rp.ne_zero))
      have par : (2^(r^j)+1)%2=1 := by
        rw [Nat.add_mod,modpow]
      exact (by omega : ¬(2^(r^j)+1)%2=0) (Nat.even_iff.mp even)
    have two := qp.two_le
    omega
  have fresh : ¬q∣x+1 := by
    intro h
    have modq' := congrArg (fun v : ℤ => (v:ZMod q)) geom
    push_cast at modq'
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dq
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e
    have one : -(x:ZMod q)=1 := by linear_combination -e
    rw [zero,one] at modq'
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at modq'
    have qr := (prime_dvd_prime_iff_eq qp rp).mp ((ZMod.natCast_eq_zero_iff _ _).mp modq'.symm)
    subst q
    let : Fact r.Prime := ⟨rp⟩
    have fixed (s : ℕ) : (2:ZMod r)^(r^s)=2 := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have xx : (x:ZMod r)=2 := by simpa only [x,k,Nat.cast_pow,Nat.cast_ofNat] using fixed (j-1)
    rw [xx] at one
    have z3 : (3:ZMod r)=0 := by linear_combination -one
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp z3
    have le := Nat.le_of_dvd (by decide : 0<3) d
    omega
  let : Fact q.Prime := ⟨qp⟩
  have yes : (-(2:ZMod q))^(r^j)=1 := by
    rw [(odd.pow : Odd (r^j)).neg_pow]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
    push_cast at z
    linear_combination -z
  have nope : (-(2:ZMod q))^k≠1 := by
    intro e
    rw [ko.neg_pow] at e
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [x]
    push_cast
    linear_combination -e
  obtain ⟨t,tj,te⟩ := (Nat.dvd_prime_pow rp).mp (orderOf_dvd_of_pow_eq_one yes)
  have teq : t=j := by
    by_contra ne
    have order : orderOf (-(2:ZMod q))∣k := by
      rw [te]
      exact pow_dvd_pow _ (by omega)
    exact nope (orderOf_dvd_iff_pow_eq_one.mp order)
  have ex : (2^(r^j)+1).factorization q=Q.factorization q := by
    have q0 : Q≠0 := by omega
    rw [ke,pow_mul]
    change (x^r+1).factorization q=_
    rw [fac,Nat.factorization_mul (Nat.succ_ne_zero x) q0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd fresh,zero_add]
  exact ⟨q,qp,qlarge,modq,whole,ex ▸ oddval,by simpa [teq] using te⟩



#print axioms primitive_layer
end UnitaryResearch.PrimitiveParity
