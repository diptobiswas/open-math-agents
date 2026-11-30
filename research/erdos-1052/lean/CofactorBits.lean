import CofactorRemainder
/-! The sum of the binary lengths of the odd shifts is bounded by the
length of their product and their count. -/
namespace UnitaryResearch.CofactorBits
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorRemainder
set_option maxHeartbeats 1800000
theorem sumLogs (n : ℕ) : (∑p∈O n,Nat.log 2 (oddShift n p))≤Nat.log 2 (cof n) := by
  apply (Nat.le_log_iff_pow_le (by decide) (positive n).ne').mpr
  rw [←prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun p _ => Nat.pow_log_le_self 2 (shift_pos n p).ne')
theorem lengths (n : ℕ) : (∑p∈O n,bitBudget (oddShift n p))≤(O n).card+bitBudget (cof n) := by
  simp only [bitBudget,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have :=sumLogs n
  omega
theorem count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : (O n).card≤2+2*bitBudget (cof n) := by
  let K:=bitBudget (cof n)
  have m : 2^(mixed n).card≤cof n := (Nat.pow_le_pow_left (by decide : 2≤3) _).trans (size n)
  have sub : mixed n⊆O n := filter_subset ..
  have parts:=card_sdiff_add_card_eq_card sub
  change (CofactorBalance.pure n).card+(mixed n).card=(O n).card at parts
  have pure : 2^(CofactorBalance.pure n).card≤3*cof n := by
    apply le_trans _ (MersenneCore.mass hn)
    rw [←prod_const]
    apply prod_le_prod'
    intro p hp
    have b:=(mem_sdiff.mp hp).1
    exact (Nat.prime_of_mem_primeFactors (mem_of_mem_erase b)).two_le.trans (Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase b);omega) p)
  have mix : (mixed n).card≤K := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (m.trans (bitBound _))
  have pureBound : (CofactorBalance.pure n).card≤2+K := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact pure.trans (Nat.mul_le_mul (by decide : 3≤2^2) (bitBound _))
  change (O n).card≤2+2*K
  omega

theorem digits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let a:=n.factorization 2
    let t:=(O n).card
    let K:=bitBudget (cof n)
    a≤4*t*(2+K)+4*(2*t+1)*(t+K) := by
  let a:=n.factorization 2
  let t:=(O n).card
  let k:=cof n
  let K:=bitBudget k
  let v (p : ℕ):=(1+X n p).factorization 2
  have bal : (∑p∈O n,v p)=1+a := BinarySlack.balance hn
  have tp : 0<t := by
    by_contra! z
    have em : O n=∅ := card_eq_zero.mp (show (O n).card=0 by change t=0;omega)
    rw [em,sum_empty] at bal;omega
  have per p (hp : p∈O n) : v p≤a/(2*t)+2*(2+K+(2*t+1)*bitBudget (oddShift n p)) := by
    have prime:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    have od : Odd (X n p) := (prime.odd_of_ne_two (ne_of_mem_erase hp)).pow
    have iv : 0<v p := Nat.prime_two.factorization_pos_of_dvd (by positivity) (by obtain ⟨u,hu⟩:=od;omega)
    have d:=dvd_prod_of_mem (X n) hp
    rw [decomposition hn,Nat.mul_comm] at d
    exact exponent (x:=X n p) (pow_pos prime.pos _) iv (shift_pos n p) (positive n) tp (by rw [Nat.add_comm (X n p) 1];exact Nat.ordProj_mul_ordCompl_eq_self _ _) d
  have h:=sum_le_sum per
  simp_rw [Nat.mul_add] at h
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at h
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [bal] at h
  have b:=lengths n
  change (∑p∈O n,bitBudget (oddShift n p))≤t+K at b
  have used:=Nat.mul_le_mul_left (2*(2*t+1)) b
  have div:=(Nat.div_mul_le_self a (2*t))
  change a≤4*t*(2+K)+4*(2*t+1)*(t+K)
  change (1+a)≤t*(a/(2*t))+(t*(2*2+2*K)+2*((2*t+1)*(∑p∈O n,bitBudget (oddShift n p)))) at h
  nlinarith only [h,used,div]
#print axioms count
#print axioms digits
end UnitaryResearch.CofactorBits
