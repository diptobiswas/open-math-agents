import HarmonicPressure

/-! A cardinality-free reciprocal bound that covers the odd binary exponent branch,
including numbers divisible by three. -/
namespace UnitaryResearch.OddHarmonic
open Finset UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch
open UnitaryResearch.HarmonicPressure UnitaryResearch.NoSingleRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 1000000

theorem isolated_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 7≤n.factorization 2) (three : n.factorization 3=1)
    (isolated : ∀ p ∈ simple n, ¬3∣p+1) :
    (1:ℚ)/100 < ∑ p ∈ repeatedOdd n, (1:ℚ)/p := by
  classical
  by_contra! budget
  let R := repeatedOdd n
  let P := (simple n).erase 3
  let O := n.primeFactors.erase 2
  let W (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  have rp p (hp : p∈R) : Nat.Prime p ∧ p≠2 ∧ 5≤p ∧ 2≤n.factorization p := by
    obtain ⟨pf,n2,rep⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have n3 : p≠3 := by rintro rfl; omega
    have n4 : p≠4 := by rintro rfl; norm_num at pr
    exact ⟨pr,n2,by have := pr.two_le; omega,rep⟩
  have sub : P ⊆ simple n := erase_subset _ _
  have closed (p) (hp : p∈P) (c) (hc : c∈simple n) (dvd : c∣p+1) : c∈P := by
    refine mem_erase.mpr ⟨?_,hc⟩
    rintro rfl
    exact isolated p (sub hp) dvd
  obtain ⟨L,inP,smooth,paths⟩ := restricted_forest hn P sub closed
  have roots := forest_sum_general R L (fun p hp => ⟨(rp p hp).1,(rp p hp).2.1⟩) (by
    intro q hq
    have mem := (mem_filter.mp (sub (inP hq))).1
    have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mem)
    have n2 := ne_of_mem_erase mem
    have n3 := ne_of_mem_erase (inP hq)
    exact ⟨pr,by have := pr.two_le; omega,smooth q hq⟩) (1/100) (2/99)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) budget
  have threePF : 3 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have threeS : 3∈simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,threePF⟩,three⟩
  have simpleBound : ∏ p ∈ simple n, (1+W p) ≤ (4/3)*(145/100)*(99/97) := by
    have eq : ∏ p ∈ simple n, (1+W p) = ∏ p ∈ simple n, (1+1/(p:ℚ)) :=
      prod_congr rfl (fun p hp => by simp only [W,(mem_filter.mp hp).2,pow_one])
    rw [eq,←mul_prod_erase _ _ threeS]
    have le := mul_le_mul_of_nonneg_left (paths.trans roots) (by norm_num : (0:ℚ)≤4/3)
    change (1+1/(3:ℚ))*(∏ p ∈ P, (1+1/(p:ℚ))) ≤ _
    linarith
  have repeatSum : ∑ p ∈ R, W p ≤ 1/500 := by
    have e : ∑ p ∈ R, W p ≤ ∑ p ∈ R, (1/5:ℚ)*(1/(p:ℚ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,_,big,rep⟩ := rp p hp
      have pq : (5:ℚ)≤p := by exact_mod_cast big
      have pw := pow_le_pow_right₀ (by linarith : (1:ℚ)≤p) rep
      have ge : (5:ℚ)*p ≤ (p:ℚ)^n.factorization p := by nlinarith [mul_le_mul_of_nonneg_right pq (by linarith : (0:ℚ)≤p)]
      dsimp [W]
      calc 1/(p:ℚ)^n.factorization p ≤ 1/(5*p) := one_div_le_one_div_of_le (by positivity) ge
           _ = _ := by ring
    rw [←Finset.mul_sum] at e
    change ∑ p ∈ R, (1:ℚ)/p ≤ 1/100 at budget
    linarith
  have repeatedBound := small_weights R W (fun p => by dsimp [W]; positivity) _ repeatSum (by norm_num)
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 129/128 := by
    have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large
    norm_num at pw
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<128) pw]
  have partition : O.filter (fun p => ¬n.factorization p=1) = R := by
    ext p
    constructor
    · intro hp
      obtain ⟨ho,ne⟩ := mem_filter.mp hp
      have pf := mem_of_mem_erase ho
      have pos := fact_pos pf
      exact mem_filter.mpr ⟨pf,ne_of_mem_erase ho,by omega⟩
    · intro hp
      obtain ⟨pf,ne,rep⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,pf⟩,by omega⟩
  have weight := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ O,(1+W p))=2 at weight
  rw [←prod_filter_mul_prod_filter_not O (fun p => n.factorization p=1),partition] at weight
  change (1+1/(2:ℚ)^n.factorization 2)*((∏ p ∈ simple n,(1+W p))*(∏ p ∈ R,(1+W p)))=2 at weight
  have total := mul_le_mul bin (mul_le_mul simpleBound repeatedBound (by
    apply prod_nonneg; intro p _; dsimp [W]; positivity) (by norm_num)) (by
    dsimp [W]; positivity) (by norm_num)
  rw [weight] at total
  norm_num at total

theorem odd_binary_reciprocal_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 7≤n.factorization 2) (odd : Odd (n.factorization 2)) :
    (1:ℚ)/100 < ∑ p ∈ repeatedOdd n, (1:ℚ)/p := by
  classical
  by_contra! small
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have source := (UnitaryResearch.three_hit 2 _ odd.pos.ne').mpr ⟨by decide,odd⟩
  have d := source.trans (UnitaryResearch.SieveConstraints.shifted_component_dvd hn two)
  have threepf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(Nat.prime_three.dvd_mul.mp d).resolve_left (by decide),hn.2.ne'⟩
  have one : n.factorization 3=1 := by
    have pos := fact_pos threepf
    by_contra ne
    have rep : 3∈repeatedOdd n := mem_filter.mpr ⟨threepf,by decide,by omega⟩
    have low := single_le_sum (f:=fun p : ℕ => (1:ℚ)/p) (fun _ _ => by positivity) rep
    linarith
  obtain ⟨r,⟨_,_,_,rest⟩,_⟩ := UnitaryResearch.single_three_classification hn one
  have r2 : r=2 := by
    by_contra ne
    have binary := rest 2 two (by decide) (Ne.symm ne)
    omega
  have isolated (p) (hp : p∈simple n) : ¬3∣p+1 := by
    obtain ⟨ho,onep⟩ := mem_filter.mp hp
    by_cases eq : p=3
    · rw [eq]; decide
    · have neq : p≠r := r2 ▸ ne_of_mem_erase ho
      have res := rest p (mem_of_mem_erase ho) eq neq
      rw [onep,pow_one] at res
      omega
  exact (not_lt_of_ge small) (isolated_three hn large one isolated)

#print axioms isolated_three
#print axioms odd_binary_reciprocal_sum
end UnitaryResearch.OddHarmonic
