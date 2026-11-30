import FermatBranch
import PrimePowerBranch
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-! A complete exclusion for the three-free, pure-power binary exponent family. -/
namespace UnitaryResearch.NoSingleRepeat
open Nat Finset UnitaryResearch.PrimePowerBranch UnitaryResearch.FermatBranch

theorem repeated_iff {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    p ∈ repeatedOdd n ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
  constructor
  · intro h
    obtain ⟨hp,ne,e⟩ := Finset.mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors hp
    exact ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
  · rintro ⟨pr,ne,dvd⟩
    have dp := (dvd_pow_self p (by decide : 2 ≠ 0)).trans dvd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dp,hn⟩,ne,
      (pr.pow_dvd_iff_le_factorization hn).mp dvd⟩

theorem small_single_repeat {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (no3 : ¬3 ∣ n) (card : (repeatedOdd n).card ≤ 1) (mem : q ∈ repeatedOdd n) :
    q < 2100 := by
  by_contra! hq
  have eq : repeatedOdd n = {q} := by
    apply Finset.eq_of_subset_of_card_le (s := {q}) (t := repeatedOdd n) _ _ |>.symm
    · simpa
    · simpa using card
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
  have small := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_adic_le_nine_of_sparse_nonsimple
    (N := {q}) hn (by
      intro z hz
      simp only [Finset.mem_singleton] at hz
      subst z
      exact ⟨prime,by omega,by simp only [Finset.card_singleton]; omega⟩) (by
      simp only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one]
      have hQ : (2100 : ℚ) ≤ q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith) (by
      intro r hr nr out
      have ep := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
      by_contra h
      apply out
      rw [← eq]
      exact Finset.mem_filter.mpr ⟨hr,nr,by omega⟩) (fun _ _ h => False.elim (no3 h))
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound
    hn (repeated_iff hn.2.ne') no3
  omega

theorem impossible_high_two_part {n t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (no3 : ¬3 ∣ n) (card : (repeatedOdd n).card ≤ 1)
    (ht : 7 ≤ t) (mo : Odd m) (ha : n.factorization 2 = 2^t*m) : False := by
  obtain ⟨q,hq,big,res,even,_,refineDiv⟩ := fermat_witness hn no3 (by omega) mo ha
  have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨j,ej⟩ := even
  have upper := small_single_repeat hn no3 card (Finset.mem_filter.mpr ⟨hq,by omega,by omega⟩)
  have p512 : 512 ∣ q-1 := (show (2:ℕ)^9 ∣ 2^(t+2) from pow_dvd_pow _ (by omega)).trans
    (refineDiv (by omega))
  have val : q = 1025 := by omega
  have pr := Nat.prime_of_mem_primeFactors hq
  rw [val] at pr
  exact (by norm_num : ¬Nat.Prime 1025) pr

/-- Every three-free unitary perfect number whose binary exponent is a power of 2
would have to contain at least two distinct repeated odd primes. -/
theorem pure_binary_requires_two_repeats {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (no3 : ¬3 ∣ n) (ha : n.factorization 2 = 2^t) : 2 ≤ (repeatedOdd n).card := by
  by_contra! card
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound
    hn (repeated_iff hn.2.ne') no3
  rw [← Nat.factorization_def _ Nat.prime_two,ha] at low
  have ht : 7 ≤ t := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 6 by omega)
    norm_num at le
    omega
  exact impossible_high_two_part (m := 1) hn no3 (by omega) ht (by decide) (by simpa using ha)

#print axioms impossible_high_two_part
#print axioms pure_binary_requires_two_repeats
end UnitaryResearch.NoSingleRepeat
