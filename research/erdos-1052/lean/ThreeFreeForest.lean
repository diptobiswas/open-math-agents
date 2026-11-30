import ForestRoots
import PrimeForest

/-! Every three-free unitary perfect number needs at least two distinct odd prime squares. -/
namespace UnitaryResearch.ThreeFreeForest
open Finset UnitaryResearch.PrimeForest UnitaryResearch.NoSingleRepeat UnitaryResearch.PrimePowerBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq lower_bound)
set_option maxHeartbeats 800000

theorem two_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    2 ≤ (repeatedOdd n).card := by
  classical
  by_contra! small
  obtain ⟨_,_,hres,_,⟨z,zm,zr,_⟩,_⟩ := branch_none hn (repeated_iff hn.2.ne') no3
  have ⟨zp,z2,_⟩ := (repeated_iff hn.2.ne' z).mp zm
  have z5 : 5≤z := by have := zp.two_le; omega
  have ze := (mem_filter.mp zm).2.2
  have zpf := (mem_filter.mp zm).1
  have zodd : z ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨z2,zpf⟩
  have only (q) (hq : q ∈ repeatedOdd n) : q=z := by
    by_contra ne
    have sub : ({q,z}:Finset ℕ) ⊆ repeatedOdd n := by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hq zm
    have le := card_le_card sub
    rw [card_pair ne] at le
    omega
  have del : (n.primeFactors.erase 2).erase z = simple n := by
    ext p
    constructor
    · intro hp
      obtain ⟨nz,mem⟩ := mem_erase.mp hp
      have pf := mem_of_mem_erase mem
      have pos := fact_pos pf
      refine mem_filter.mpr ⟨mem,?_⟩
      by_contra h
      exact nz (only p (mem_filter.mpr ⟨pf,ne_of_mem_erase mem,by omega⟩))
    · intro hp
      obtain ⟨mem,eq⟩ := mem_filter.mp hp
      exact mem_erase.mpr ⟨by intro h; subst p; omega,mem⟩
  obtain ⟨L,sub,smooth,paths⟩ := forest hn
  have roots := ForestRoots.roots_bound z5 zr L (by
    intro q hq
    obtain ⟨hodd,one⟩ := mem_filter.mp (sub hq)
    have q2 := ne_of_mem_erase hodd
    have mem := mem_of_mem_erase hodd
    have prime := Nat.prime_of_mem_primeFactors mem
    have res := hres q mem q2 one
    have h7 : 7≤q := by
      have p2 := prime.two_le
      have n4 : q≠4 := by rintro rfl; norm_num at prime
      omega
    have even : 2∣q+1 := by rcases prime.eq_two_or_odd with he|ho <;> omega
    refine ⟨h7,res,(q+1).factorization 2,(q+1).factorization z,
      Nat.prime_two.factorization_pos_of_dvd (by omega) even, smooth_pair z2 ?_⟩
    intro c hp ne dvd
    exact only c (smooth q hq c hp ne dvd))
  have a := lower_bound hn (repeated_iff hn.2.ne') no3
  rw [← fact2_eq] at a
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 65/64 := by
    have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 6≤n.factorization 2 by omega)
    norm_num at pw
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<64) pw]
  have exc : 1+1/(z:ℚ)^n.factorization z ≤ 26/25 := by
    have zq : (5:ℚ) ≤ z := by exact_mod_cast z5
    have pw := pow_le_pow_right₀ (by linarith : (1:ℚ)≤z) ze
    have ge : (25:ℚ) ≤ (z:ℚ)^n.factorization z := by nlinarith
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<25) ge]
  have weight := weight_eq hn
  rw [←mul_prod_erase _ _ zodd, del] at weight
  have ep : (∏ p ∈ simple n, (1+1/(p:ℚ)^n.factorization p)) =
      ∏ p ∈ simple n, (1+1/(p:ℚ)) := prod_congr rfl (fun p hp => by
        rw [(mem_filter.mp hp).2,pow_one])
  rw [ep,←mul_assoc] at weight
  have ratio := mul_le_mul (mul_le_mul bin exc (by positivity) (by norm_num)) (paths.trans roots)
    (prod_nonneg fun p _ => by positivity) (by norm_num)
  rw [weight] at ratio
  norm_num at ratio

#print axioms two_repeated_odd_primes
end UnitaryResearch.ThreeFreeForest
