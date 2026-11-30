import CofactorParity
import Mathlib.NumberTheory.LucasLehmer
/-! Restrictions on the remaining repeated prime when the other cofactor
prime occurs once. -/
namespace UnitaryResearch.CofactorPartner
open Finset Nat UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorPairModel
open UnitaryResearch.CofactorParity UnitaryResearch.SplitModel
set_option maxHeartbeats 2200000

theorem raw {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pair : (cof n).primeFactors={p,q}) :
    ∃ i j : ℕ,p^n.factorization p+1=2^i*q^j := by
  have pf : p∈(cof n).primeFactors:=pair ▸ mem_insert_self ..
  have pb:=base hn pf
  have eq:=Nat.eq_prime_pow_of_unique_prime_dvd (shift_pos n p).ne' (p:=q) (fun {r} rp d => by
    have m : r∈(cof n).primeFactors:=Nat.mem_primeFactors.mpr ⟨rp,d.trans (dvd_prod_of_mem (oddShift n) pb),(positive n).ne'⟩
    rw [pair,mem_insert,mem_singleton] at m
    exact m.resolve_left (fun h => not_self pb (h ▸ d)))
  have t:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^_*oddShift n p=1+X n p at t
  exact ⟨_,_,(Nat.add_comm ..).trans (eq ▸ t.symm)⟩

theorem no_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no : ¬3∣cof n) (ev : ¬Odd (n.factorization 2)) : ¬3∣n := by
  intro dn
  have eq:=(Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  change (∏ p∈n.primeFactors,X n p)=n at eq
  rw [←mul_prod_erase _ _ (two hn)] at eq
  change 2^n.factorization 2*(∏ p∈O n,X n p)=n at eq
  rw [decomposition hn] at eq
  rcases Nat.prime_three.dvd_mul.mp (eq ▸ dn) with db|odd
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow db)
  · have d:=(Nat.prime_three.dvd_mul.mp odd).resolve_right no
    have pos:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two hn)
    exact ev ((UnitaryResearch.three_hit 2 _ (by omega)).mp (by simpa only [add_comm 1] using d)).2
theorem odd_base {n p q e i : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : (cof n).primeFactors={p,q}) (sole : shared n={p}) (pp : p.Prime) (pn : p≠2)
    (eg : 2≤e) (oe : Odd e) (first : p+1=2^i) (eq : p^e+1=(p+1)*q) : p=3 := by
  by_contra p3
  have pm:=four pp pn first
  have p5 : p≠5 := by omega
  have growth:=OddPowerQuotient.large (by have := pp.two_le;omega : 3≤p) eg
  rw [eq] at growth
  have big : e<q := Nat.lt_of_mul_lt_mul_left growth
  have q3 : q≠3 := by obtain ⟨j,hj⟩:=oe;omega
  have nc : ¬3∣cof n := by
    intro d
    have m:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,(positive n).ne'⟩
    rw [pair,mem_insert,mem_singleton] at m
    omega
  by_cases isodd : Odd (n.factorization 2)
  · exact ((OddSingleton.primes hn isodd sole).resolve_left p3) |> p5
  · have b:=SharedTail.after_one hn (no_three hn nc isodd) p
    rw [sole,erase_singleton] at b
    norm_num [ResidueSmooth.mass] at b

theorem even_base {p q e h j : ℕ} (pp : p.Prime) (pn : p≠2) (qp : q.Prime) (qn : q≠2)
    (ev : Even e) (ep : 0<e) (first : p^e+1=2*q) (next : q+1=2^h*p^j) : p=3 := by
  have jp : 0<j := by
    by_contra! no
    rw [show j=0 by omega,pow_zero,mul_one] at next
    have qm:=four qp qn next
    have d : q∣p^e+1 := first ▸ dvd_mul_left ..
    exact (Nat.not_even_iff_odd.mpr (opposite_odd qp qm d)) ev
  have dv : p∣q+1 := next ▸ dvd_mul_of_dvd_right (dvd_pow_self p jp.ne') _
  letI : Fact p.Prime:=⟨pp⟩
  have xx:=congrArg (fun z : ℕ => (z:ZMod p)) first
  have yy:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at xx yy
  rw [ZMod.natCast_self,zero_pow ep.ne',zero_add] at xx
  have z : (3:ZMod p)=0 := by linear_combination xx+2*yy
  exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp z)

theorem even_three {e q h j : ℕ} (ep : 2≤e) (first : 3^e+1=2*q) (next : q+1=2^h*3^j) : e=2 := by
  have three : 3∣q+1 := by have d : 3∣3^e := dvd_pow_self 3 (by omega);omega
  have nine : ¬9∣q+1 := by have d : 9∣3^e := pow_dvd_pow 3 ep;omega
  have val : j=1 := by
    by_cases z : j=0
    · rw [z,pow_zero,mul_one] at next
      exact ((by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow (next ▸ three))).elim
    · by_contra no
      exact nine (next ▸ dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 2≤j by omega)) _)
  rw [val,pow_one] at next
  have den : 3^(e-1)+1=2^(h+1) := by
    rw [show e=e-1+1 by omega,pow_succ] at first
    rw [pow_succ];omega
  have eq:=PureExponent.simple Nat.prime_three (by decide) (by omega : 0<e-1) den
  omega

theorem odd_three {q e t j : ℕ} (qp : q.Prime) (eg : 2≤e)
    (first : 3^e+1=4*q) (next : q+1=2^t*3^j) : e=3 := by
  have no : ¬3∣q+1 := by have d : 3∣3^e := dvd_pow_self 3 (by omega);omega
  have z : j=0 := by by_contra ne;exact no (next ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 ne) _)
  rw [z,pow_zero,mul_one] at next
  have prime : t.Prime := Nat.Prime.of_mersenne (by change Nat.Prime (2^t-1);rwa [←next,Nat.add_sub_cancel])
  have nine : 9∣3^e := pow_dvd_pow 3 eg
  have rem : 2^t%9=8 := by omega
  have sem : Nat.ModEq 9 (2^6) 1 := by decide
  have reduce := (sem.pow (t/6)).mul (Nat.ModEq.refl (2^(t%6)))
  rw [←pow_mul,←pow_add,show 6*(t/6)+t%6=t by omega,one_pow,one_mul] at reduce
  change 2^t%9=2^(t%6)%9 at reduce
  have td : 3∣t := by
    have lb := Nat.mod_lt t (by decide : 0<6)
    generalize hh : t%6=v at reduce lb
    interval_cases v <;> norm_num at reduce <;> omega
  have t3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp td
  rw [←t3] at next
  have val : 3^e=3^3 := by norm_num at next ⊢;omega
  exact Nat.pow_right_injective (by decide : 2≤3) val
#print axioms even_base
#print axioms odd_three
end UnitaryResearch.CofactorPartner
