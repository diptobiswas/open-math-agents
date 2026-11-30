import PrimitiveParity
/-! A prime divisor of each odd-prime binary layer occurs to odd valuation
and is three modulo eight. -/
namespace UnitaryResearch.PrimitiveEight
open Nat Finset
set_option maxHeartbeats 1500000

theorem residue {p d : ℕ} (pr : p.Prime) (pn : p≠2) (odd : Odd d) (dv : p∣2^d+1) :
    p%8=1 ∨ p%8=3 := by
  letI : Fact p.Prime := ⟨pr⟩
  apply (ZMod.exists_sq_eq_neg_two_iff pn).mp
  obtain ⟨k,ek⟩ := odd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [←pow_two,←pow_mul,show (k+1)*2=d+1 by omega,pow_succ]
  linear_combination -2*z

theorem primitive {r : ℕ} (pr : r.Prime) (rm : r%6=1) :
    ∃ p : ℕ,p.Prime ∧ p%8=3 ∧ p≠3 ∧ 2*r<p ∧ p∣2^r+1 ∧ Odd ((2^r+1).factorization p) := by
  have rg : 7≤r := by have := pr.two_le; omega
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  obtain ⟨Q,eq⟩ := (show 3∣2^r+1 by simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow 2 1)
  have e8 : 8∣2^r := pow_dvd_pow 2 (by omega : 3≤r)
  have m8 : Q%8=3 := by omega
  have q0 : Q≠0 := by omega
  have rd : r=6*(r/6)+1 := by omega
  have v9 : (2:ZMod 9)^r=2 := by
    conv_lhs => rw [rd,pow_succ,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow]
    simp
  have n3 : ¬3∣Q := by
    intro d
    have nine : 9∣2^r+1 := eq ▸ mul_dvd_mul_left 3 d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr nine
    push_cast at z
    rw [v9] at z
    contradiction
  have data p (h : p∈Q.primeFactors) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣2^r+1 ∧ (p%8=1 ∨ p%8=3) := by
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp h
    have pd := d.trans (eq ▸ dvd_mul_left Q 3)
    have p2 : p≠2 := fun e => by subst p; omega
    exact ⟨pp,p2,fun e => n3 (e ▸ d),pd,residue pp p2 ro pd⟩
  have witness : ∃ p∈Q.primeFactors,p%8=3 ∧ Odd (Q.factorization p) := by
    by_contra! no
    have prod := congrArg (fun v : ℕ => (v:ZMod 8)) (Nat.prod_primeFactors_pow_factorization q0)
    push_cast at prod
    have each p (hp : p∈Q.primeFactors) : (p:ZMod 8)^Q.factorization p=1 := by
      rcases (data p hp).2.2.2.2 with one|three
      · rw [←ZMod.natCast_mod p 8,one,Nat.cast_one,one_pow]
      · rcases Nat.even_or_odd (Q.factorization p) with ⟨k,hk⟩|odd
        · rw [←ZMod.natCast_mod p 8,three,hk,←two_mul,pow_mul]
          change ((3:ZMod 8)^2)^k=1
          rw [show (3:ZMod 8)^2=1 by decide,one_pow]
        · exact (no p hp three odd).elim
    rw [prod_congr rfl each,prod_const_one,←ZMod.natCast_mod Q 8,m8] at prod
    contradiction
  obtain ⟨p,mem,pm,odd⟩ := witness
  obtain ⟨pp,p2,p3,pd,_⟩ := data p mem
  letI : Fact p.Prime := ⟨pp⟩
  have pow : (-(2:ZMod p))^r=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr pd
    push_cast at z
    rw [ro.neg_pow]
    linear_combination -z
  have ne : -(2:ZMod p)≠1 := by
    intro h
    have z : (3:ZMod p)=0 := by linear_combination -h
    exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp z))
  have ord : orderOf (-(2:ZMod p))=r := (Nat.dvd_prime pr).mp (orderOf_dvd_of_pow_eq_one pow) |>.resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))
  have nz : -(2:ZMod p)≠0 := neg_ne_zero.mpr (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)))
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at d
  have two : 2∣p-1 := by omega
  have cope := Nat.prime_two.coprime_iff_not_dvd.mpr ro.not_two_dvd_nat
  have hi := Nat.le_of_dvd (n:=p-1) (by have := pp.two_le; omega) (cope.mul_dvd_of_dvd_of_dvd two d)
  have val : (2^r+1).factorization p=Q.factorization p := by
    rw [eq,Nat.factorization_mul (by decide : (3:ℕ)≠0) q0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d => p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d)),zero_add]
  exact ⟨p,pp,pm,p3,by omega,pd,val ▸ odd⟩

#print axioms primitive
end UnitaryResearch.PrimitiveEight
