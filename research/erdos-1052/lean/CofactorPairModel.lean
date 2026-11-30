import OddPowerQuotient
import ThreeAnchor
import OddSingleton
import SharedTail
/-! With two distinct cofactor primes, a repeated cofactor prime has a
shift supported on two and the other prime. -/
namespace UnitaryResearch.CofactorPairModel
open Finset Nat UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.SplitModel
set_option maxHeartbeats 2000000
theorem cof_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : cof n∣n := by
  have oddpart:=prod_dvd_prod_of_subset (O n) n.primeFactors (X n) (erase_subset ..)
  rw [show (∏ p∈n.primeFactors,X n p)=n from (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm,decomposition hn] at oddpart
  exact (dvd_mul_left ..).trans oddpart
theorem oddcof (n : ℕ) : Odd (cof n) := by
  apply Nat.not_even_iff_odd.mp
  intro e
  obtain ⟨p,_,d⟩:=Nat.prime_two.prime.dvd_finsetProd_iff _ |>.mp (even_iff_two_dvd.mp e)
  exact odd_shift n p d
theorem base {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r∈(cof n).primeFactors) : r∈O n := by
  obtain ⟨pr,d,_⟩:=Nat.mem_primeFactors.mp hr
  exact mem_erase.mpr ⟨fun e => (oddcof n).not_two_dvd_nat (e ▸ d),Nat.mem_primeFactors.mpr ⟨pr,d.trans (cof_dvd hn),hn.2.ne'⟩⟩
theorem shared_mem {n r : ℕ} (hr : r∈shared n) : r∈(cof n).primeFactors := by
  obtain ⟨ro,high⟩:=mem_filter.mp hr
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro)
  have n2:=ne_of_mem_erase ro
  obtain ⟨p,hp,u,hu,diff⟩:=one_lt_card.mp high
  obtain ⟨pf,pd⟩:=mem_filter.mp hp
  obtain ⟨uf,ud⟩:=mem_filter.mp hu
  apply Nat.mem_primeFactors.mpr ⟨pr,_,(positive n).ne'⟩
  by_cases e : p=2
  · exact CofactorOne.supplier (mem_erase.mpr ⟨fun h => diff (e.trans h.symm),uf⟩) pr n2 ud
  · exact CofactorOne.supplier (mem_erase.mpr ⟨e,pf⟩) pr n2 pd
theorem not_self {n p : ℕ} (hp : p∈O n) : ¬p∣oddShift n p := by
  intro d
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have pos:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase hp)
  have pow : p∣X n p := dvd_pow_self _ (by omega)
  exact pr.not_dvd_one ((Nat.dvd_add_left pow).mp (d.trans (Nat.ordCompl_dvd ..)))
theorem other {n p : ℕ} (hp : p∈O n) (rep : 2≤n.factorization p) :
    ∃ q∈(cof n).primeFactors,q≠p := by
  have no : oddShift n p≠1 := by
    intro e
    have ex:=PureExponent.of_mem (mem_sdiff.mpr ⟨hp,fun h => (mem_filter.mp h).2 e⟩ : p∈CofactorBalance.pure n)
    omega
  obtain ⟨q,pr,d⟩:=Nat.exists_prime_and_dvd no
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨pr,d.trans (dvd_prod_of_mem (oddShift n) hp),(positive n).ne'⟩,fun e => not_self hp (e ▸ d)⟩

structure Link (n p q : ℕ) where
  i : ℕ
  j : ℕ
  pos : 0<j
  cap : j≤n.factorization q
  eq : p^n.factorization p+1=2^i*q^j
theorem link {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pair : (cof n).primeFactors={p,q})
    (ne : p≠q) (rep : 2≤n.factorization p) : Nonempty (Link n p q) := by
  have pf : p∈(cof n).primeFactors := pair ▸ mem_insert_self ..
  have qf : q∈(cof n).primeFactors := pair ▸ mem_insert_of_mem (mem_singleton_self q)
  have qp:=Nat.prime_of_mem_primeFactors qf
  have pb:=base hn pf
  have val:=Nat.eq_prime_pow_of_unique_prime_dvd (shift_pos n p).ne' (p:=q) (fun {r} rp d => by
    have member : r∈(cof n).primeFactors := Nat.mem_primeFactors.mpr ⟨rp,d.trans (dvd_prod_of_mem (oddShift n) pb),(positive n).ne'⟩
    rw [pair,mem_insert,mem_singleton] at member
    exact member.resolve_left (fun e => not_self pb (e ▸ d)))
  let j:=(oddShift n p).primeFactorsList.length
  have eq : oddShift n p=q^j := val
  have pos : 0<j := by
    by_contra! no
    rw [show j=0 by omega,pow_zero] at eq
    have e:=PureExponent.of_mem (mem_sdiff.mpr ⟨pb,fun h => (mem_filter.mp h).2 eq⟩ : p∈CofactorBalance.pure n)
    omega
  have dv : q^j∣n := eq ▸ (dvd_prod_of_mem (oddShift n) pb).trans (cof_dvd hn)
  refine ⟨(1+X n p).factorization 2,j,pos,(qp.pow_dvd_iff_le_factorization hn.2.ne').mp dv,?_⟩
  have term:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^_*oddShift n p=1+X n p at term
  rw [eq] at term
  exact (Nat.add_comm ..).trans term.symm
#print axioms link
end UnitaryResearch.CofactorPairModel
