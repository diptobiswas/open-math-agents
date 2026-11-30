import PowerSlotRules
/-! Removing an exact collection of known odd prime powers leaves a numerator budget. -/
namespace UnitaryResearch.PowerCore
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.PowerSlotRules
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 2500000

def rest (n : ℕ) (C : Finset ℕ) := (O n \ C).image (X n)

theorem cross {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {C : Finset ℕ} (inside : C⊆O n)
    {c d : ℕ} (core : d*(∏ p∈C,(1+X n p))=c*(∏ p∈C,X n p)) :
    (2^n.factorization 2+1)*c*(∏ q∈rest n C,(q+1))=2^(n.factorization 2+1)*d*(∏ q∈rest n C,q) := by
  let S := O n \ C
  have ce : (∏ p∈O n,X n p)=(∏ p∈S,X n p)*(∏ p∈C,X n p) := (prod_sdiff inside).symm
  have cs : (∏ p∈O n,(1+X n p))=(∏ p∈S,(1+X n p))*(∏ p∈C,(1+X n p)) := (prod_sdiff inside).symm
  have en := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  change (∏ p∈n.primeFactors,X n p)=n at en
  rw [←mul_prod_erase n.primeFactors (X n) (two hn)] at en
  change X n 2*(∏ p∈O n,X n p)=n at en
  have es := UnitaryResearch.unitary_product hn
  change (∏ p∈n.primeFactors,(1+X n p))=2*n at es
  rw [←mul_prod_erase n.primeFactors (fun p => 1+X n p) (two hn)] at es
  change (1+X n 2)*(∏ p∈O n,(1+X n p))=2*n at es
  rw [ce] at en
  rw [cs] at es
  have both := es.trans (congrArg (fun z : ℕ => 2*z) en.symm)
  have du : (∏ q∈rest n C,(q+1))=∏ p∈S,(1+X n p) := by
    unfold rest
    rw [prod_image (inject.mono sdiff_subset)]
    exact prod_congr rfl (fun _ _ => add_comm _ _)
  have dd : (∏ q∈rest n C,q)=∏ p∈S,X n p := by
    unfold rest
    rw [prod_image (inject.mono sdiff_subset)]
  have pos : 0 < ∏ p∈C,X n p := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (inside hp))).pos _)
  rw [du,dd,pow_succ]
  change (X n 2+1)*c*(∏ p∈S,(1+X n p))=X n 2*2*d*(∏ p∈S,X n p)
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    _ = (1+X n 2)*(∏ p∈S,(1+X n p))*(c*(∏ p∈C,X n p)) := by ring
    _ = ((1+X n 2)*((∏ p∈S,(1+X n p))*(∏ p∈C,(1+X n p))))*d := by rw [←core]; ring
    _ = _ := by rw [both]; ring

theorem state {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : 6≤n.factorization 2)
    {C : Finset ℕ} (inside : C⊆O n) (sharedIn : shared n⊆C) (base : ({3,7} : Finset ℕ)⊆C)
    (core : 27*(∏ p∈C,(1+X n p))=32*(∏ p∈C,X n p)) :
    State n [3,7] [3,3,3] 3 (32/27:ℚ) (65/54:ℚ) := by
  let S := rest n C
  have eq := cross hn inside core
  change (2^n.factorization 2+1)*32*(∏ q∈S,(q+1))=2^(n.factorization 2+1)*27*(∏ q∈S,q) at eq
  have sub : S⊆nodes n := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h => (mem_sdiff.mp hp).2 (sharedIn h)⟩,rfl⟩
  have ex q (hq : q∈S) : q.Coprime ([3,7] : List ℕ).prod := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1)
    have no p' (h : p'∈({3,7}:Finset ℕ)) : p≠p' := fun e => (mem_sdiff.mp hp).2 (e ▸ base h)
    change (p^_).Coprime (3*(7*1))
    apply Nat.Coprime.pow_left
    norm_num only [Nat.mul_one]
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes pp (by decide)).mpr (no 3 (by decide)),
      (Nat.coprime_primes pp (by decide)).mpr (no 7 (by decide))⟩
  have ratioEq : (1+1/(2:ℚ)^n.factorization 2)*(32/27)*ratio S=2 := by
    have nz q (hq : q∈S) : (q:ℚ)≠0 := by have := (component (SplitModel.subset (sub hq))).2.2; positivity
    have nzp : (∏ q∈S,(q:ℚ))≠0 := prod_ne_zero_iff.mpr nz
    have quot : ratio S=(∏ q∈S,((q:ℚ)+1))/(∏ q∈S,(q:ℚ)) := by
      rw [←prod_div_distrib]; apply prod_congr rfl; intro q hq; field_simp [nz q hq]
    have ce := congrArg (fun v : ℕ => (v:ℚ)) eq
    push_cast at ce
    rw [pow_succ] at ce
    rw [quot]
    field_simp
    linarith only [ce]
  have one : 0 < ratio S := prod_pos (fun q _ => by positivity)
  have gt : 1 < 1+1/(2:ℚ)^n.factorization 2 := by linarith [show 0<1/(2:ℚ)^n.factorization 2 by positivity]
  have upper : 1+1/(2:ℚ)^n.factorization 2 ≤ 65/64 := by
    have exp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) a
    norm_num at exp
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<64) exp]
  refine ⟨S,sub,ex,fun q hq => (component (SplitModel.subset (sub hq))).2.2,?_,?_,?_⟩
  · refine ⟨n.factorization 2+1,?_⟩
    change (∏ q∈S,(q+1))∣2^(_+1)*27*(∏ q∈S,q)
    rw [←eq]
    exact dvd_mul_left _ _
  · nlinarith [mul_lt_mul_of_pos_right gt one]
  · nlinarith [mul_le_mul_of_nonneg_right upper one.le]

#print axioms state
end UnitaryResearch.PowerCore
