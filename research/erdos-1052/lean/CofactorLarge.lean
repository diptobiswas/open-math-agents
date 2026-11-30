import CofactorDivisorMass
import CofactorEuler
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4
/-! A bound on individual cofactor primes also bounds the number of
components linearly in the cardinality of the support. -/
namespace UnitaryResearch.CofactorLarge
open Nat Finset ArithmeticFunction UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorCapacity
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 1800000
theorem number {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P)
    (small : ∀ q∈(cof n).primeFactors,q≤P) :
    n.primeFactors.card≤1+((cof n).primeFactors.card+1)*(1+(P-1)/2) := by
  let S:=(cof n).primeFactors
  let T:=insert 3 S
  have pr p (hp : p∈T) : p.Prime ∧ p≠2 := by
    rcases mem_insert.mp hp with eq|hm
    · subst p;exact ⟨Nat.prime_three,by decide⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hm,ne_of_mem_erase (CofactorPairModel.base hn hm)⟩
  have cap p (hp : p∈T) := (CofactorCatalog.localCap hn (pr p hp).1 (pr p hp).2 Pg small).1
  obtain ⟨_,cost⟩:=CofactorCatalog.counts hn T pr (mem_insert_self ..) (subset_insert ..)
  dsimp only at cost
  have A := sum_le_sum (s:=T) (f:=fun p => if n.factorization p=0 then 0 else 1) (g:=fun _ => (1:ℕ)) (fun _ _ => by split <;> omega)
  have B := sum_le_sum cap
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at A B
  have sz : T.card≤S.card+1 := card_insert_le ..
  change n.primeFactors.card≤1+(S.card+1)*(1+(P-1)/2)
  have eq : (S.card+1)*(1+(P-1)/2)=(S.card+1)+(S.card+1)*((P-1)/2) := by ring
  rw [eq]
  have inc:=Nat.mul_le_mul_right ((P-1)/2) sz
  omega
theorem far {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (few : (cof n).primeFactors.card≤4) :
    ∃ q∈(cof n).primeFactors,101≤q := by
  by_contra! all
  have cap:=number hn (by decide : 3≤100) (fun p hp => by have :=all p hp;omega)
  have big:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.simple_prime_lower_bound hn no3
  have inc : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))⊆n.primeFactors := (filter_subset ..).trans (erase_subset ..)
  have :=card_le_card inc
  omega
theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (1499/1000:ℚ)≤3/2-3/(4*2^n.factorization 2) := by
  have low:=(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.valuation_and_size_lower_bounds hn no3).1
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at low
  have p:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 10≤n.factorization 2 by omega)
  norm_num at p
  have z:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤3) (by norm_num : (0:ℚ)<4*1024) (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℚ)≤4))
  linarith
#print axioms number
#print axioms far
end UnitaryResearch.CofactorLarge
