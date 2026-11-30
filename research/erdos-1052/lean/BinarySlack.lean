import CyclotomicCounts
/-! An odd binary exponent pays for every unshared odd-valuation cyclotomic
witness with an additional factor of two in an odd shifted component. -/
namespace UnitaryResearch.BinarySlack
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
open UnitaryResearch.SquarefreeWitnessCount UnitaryResearch.CyclotomicCounts
set_option maxHeartbeats 1700000

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p∈O n,(1+X n p).factorization 2=1+n.factorization 2 := by
  have bal := congrArg (fun v : ℕ => v.factorization 2) (UnitaryResearch.unitary_product hn)
  change (∏ p∈n.primeFactors,(1+X n p)).factorization 2=(2*n).factorization 2 at bal
  rw [Nat.factorization_prod (g:=fun p => 1+X n p) (fun _ _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at bal
  have split := sum_erase_add n.primeFactors (fun p => (1+X n p).factorization 2) (two hn)
  have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two hn)
  have even : 2∣X n 2 := dvd_pow_self 2 (by omega)
  have zero : (1+X n 2).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  change (∑ p∈O n,(1+X n p).factorization 2)+_= _ at split
  rw [zero,add_zero,bal] at split
  exact split

theorem count {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a) (od : Odd a) :
    (O n).card+2^a.primeFactors.card ≤ a+1+((outside a)∩shared n).card+2*(exceptions a).card := by
  let T:=outside a \ shared n
  have data {p} (hp : p∈T) : p∈O n ∧ 2≤(1+X n p).factorization 2 := by
    obtain ⟨both,absent⟩:=mem_sdiff.mp hp
    obtain ⟨ib,_,oddVal⟩:=mem_filter.mp both
    obtain ⟨pf,pm⟩:=mem_filter.mp ib
    obtain ⟨pr,pd,_⟩:=Nat.mem_primeFactors.mp pf
    have pn : p≠2 := by omega
    have sh : 1+X n 2=2^a+1 := by rw [X,ea,add_comm]
    have whole := (pr.dvd_mul.mp (pd.trans (sh ▸ SieveConstraints.shifted_component_dvd hn (two hn)))).resolve_left
      (fun h => pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have val := UnitaryClosure.local_fact hn (two hn) pr pn (sh ▸ pd) absent
    rw [sh] at val
    have d4 : 4∣1+X n p := by
      obtain ⟨k,hk⟩ := val ▸ oddVal
      have r : p%4=3 := by omega
      have ex : n.factorization p=2*k+1 := hk
      have re : X n p%4=3 := by
        rw [X,ex,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (p^2),Nat.pow_mod p,r]
        norm_num [r]
      omega
    exact ⟨mem_erase.mpr ⟨pn,Nat.mem_primeFactors.mpr ⟨pr,whole,hn.2.ne'⟩⟩,
      (Nat.prime_two.pow_dvd_iff_le_factorization (n:=1+X n p) (by positivity) (k:=2)).mp d4⟩
  have sub : T⊆O n := fun _ hp => (data hp).1
  have bound : (O n).card+T.card ≤ ∑ p∈O n,(1+X n p).factorization 2 := by
    have each (p) (hp : p∈O n) : 1+(if p∈T then 1 else 0)≤(1+X n p).factorization 2 := by
      by_cases yes : p∈T
      · simpa [yes] using (data yes).2
      · have oddp := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two (ne_of_mem_erase hp)
        have odx : Odd (X n p) := oddp.pow
        have dv : 2∣1+X n p := by obtain ⟨j,eq⟩ := odx; omega
        have positive := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+X n p≠0) dv
        simp only [if_neg yes,add_zero]
        omega
    have sum := sum_le_sum each
    have filt : (O n).filter (fun p => p∈T)=T := by ext p; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [sum_add_distrib,←sum_filter,filt] at sum
    simpa using sum
  rw [balance hn,ea] at bound
  have split := card_sdiff_add_card_inter (outside a) (shared n)
  have outside := outside_count od
  change T.card+_=_ at split
  omega

#print axioms count
end UnitaryResearch.BinarySlack
