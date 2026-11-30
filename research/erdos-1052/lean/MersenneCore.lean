import CofactorBalance
/-! A pure power-of-two numerator other than four has a denominator
coprime to every odd binary numerator. Its full component divides the cofactor. -/
namespace UnitaryResearch.MersenneCore
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 1700000

theorem pure_form {n p : ℕ} (hp : p∈CofactorBalance.pure n) :
    1+X n p=2^((1+X n p).factorization 2) := by
  have h := mem_sdiff.mp hp
  have one : oddShift n p=1 := by
    by_contra no
    exact h.2 (mem_filter.mpr ⟨h.1,no⟩)
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^_ * oddShift n p=1+X n p at eq
  simpa only [one,mul_one] using eq.symm

theorem even_power {n p t : ℕ} (hp : p∈O n) (ev : Even t) (eq : 1+X n p=2^t) : X n p=3 := by
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have pn:=ne_of_mem_erase hp
  obtain ⟨j,tj⟩ := ev
  let w:=2^j
  have wp : 0<w := pow_pos (by decide) _
  have pe : X n p=(w-1)*(w+1) := by
    rw [tj,pow_add] at eq
    have add : w-1+1=w := by omega
    change 1+X n p=w*w at eq
    nlinarith only [eq,congrArg (fun z : ℕ => z*(w+1)) add]
  by_contra no
  have xp : 0<X n p := pow_pos pr.pos _
  have wbig : 2<w := by
    by_contra! small
    interval_cases w <;> simp_all
  have divides {z : ℕ} (zd : z∣X n p) (zb : 1<z) : p∣z := by
    obtain ⟨q,qp,qz⟩:=Nat.exists_prime_and_dvd (show z≠1 by omega)
    have pq := pr.eq_one_or_self_of_dvd q (qp.dvd_of_dvd_pow (qz.trans zd))
    exact (pq.resolve_left qp.ne_one) ▸ qz
  have l := divides (z:=w-1) (pe ▸ dvd_mul_right ..) (by omega)
  have r := divides (z:=w+1) (pe ▸ dvd_mul_left ..) (by omega)
  have add : w+1=(w-1)+2 := by omega
  have two:= (Nat.dvd_add_right l).mp (add ▸ r)
  exact pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp two)

theorem absent {n p a : ℕ} (hp : p∈CofactorBalance.pure n) (other : X n p≠3) : ¬p∣2^a+1 := by
  have base := (mem_sdiff.mp hp).1
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase base)
  let t:=(1+X n p).factorization 2
  have form:=pure_form hp
  have od : Odd t := (Nat.even_or_odd t).resolve_left (fun ev => other (even_power base ev form))
  letI : Fact p.Prime:=⟨pr⟩
  have f:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase base)
  have pd : p∣X n p := dvd_pow_self _ (by omega)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr pd
  have tf := congrArg (fun v : ℕ => (v:ZMod p)) form
  push_cast at tf
  rw [z,add_zero] at tf
  intro d
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zero
  have neg : (2:ZMod p)^a= -1 := by linear_combination zero
  have same : ((2:ZMod p)^a)^t=((2:ZMod p)^t)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  change 1=(2:ZMod p)^t at tf
  rw [neg,←tf,od.neg_one_pow,one_pow] at same
  have bad : (2:ZMod p)=0 := by linear_combination -same
  exact ne_of_mem_erase base ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp bad))

theorem mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p∈CofactorBalance.pure n,X n p)≤3*cof n := by
  let T:=(CofactorBalance.pure n).filter (fun p => X n p≠3)
  have inside : T⊆O n := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1
  have divides := prod_dvd_prod_of_subset T (O n) (X n) inside
  rw [decomposition hn] at divides
  have co : (∏ p∈T,X n p).Coprime (2^n.factorization 2+1) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (inside hp))
    exact (pr.coprime_iff_not_dvd.mpr (absent (mem_filter.mp hp).1 (mem_filter.mp hp).2)).pow_left _
  have bd:=Nat.le_of_dvd (positive n) (co.dvd_of_dvd_mul_left divides)
  have split:=prod_filter_mul_prod_filter_not (CofactorBalance.pure n) (fun p => X n p≠3) (X n)
  let S:=(CofactorBalance.pure n).filter (fun p => ¬ X n p≠3)
  have constant {p} (hp : p∈S) : X n p=3 := not_not.mp (mem_filter.mp hp).2
  have one : S.card≤1 := card_le_one.mpr (fun p hp q hq => ComponentModel.inject
    (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_sdiff.mp (mem_filter.mp hq).1).1 ((constant hp).trans (constant hq).symm))
  have bound : (∏ p∈S,X n p)≤3 := by
    rw [prod_congr rfl (fun p hp => constant hp),prod_const]
    simpa using (Nat.pow_le_pow_right (by decide : 0<3) one)
  change (∏ p∈T,X n p)*(∏ p∈S,X n p)=_ at split
  exact split ▸ (by simpa only [Nat.mul_comm 3] using Nat.mul_le_mul bd bound)
#print axioms mass
end UnitaryResearch.MersenneCore
