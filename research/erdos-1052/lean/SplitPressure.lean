import SplitRoots

/-! Three-free unitary perfect numbers require multiple odd primes with multiple
suppliers. The reciprocal sum counts only those primes. -/
namespace UnitaryResearch.SplitPressure
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq lower_bound)
set_option maxHeartbeats 2000000

theorem residue {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (hq : q∈P n) :
    7 ≤ q ∧ q%3=1 ∧ Odd q := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hq
  have d : q∣n := eq ▸ Nat.ordProj_dvd n p
  have s : q+1∣2*n := by
    have ed : 1+X n p=q+1 := by omega
    exact ed ▸ SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hp)
  have no : ¬3∣q := fun h => no3 (h.trans d)
  have no' : ¬3∣q+1 := fun h => no3 ((Nat.prime_three.dvd_mul.mp (h.trans s)).resolve_left (by decide))
  have od := (component hq).1
  have min := (component hq).2.2
  obtain ⟨k,hk⟩ := od
  have res : q%3=1 := by omega
  exact ⟨by omega,res,⟨k,hk⟩⟩

private theorem five {n p : ℕ} (no3 : ¬3∣n) (hp : p∈shared n) : 5 ≤ p := by
  have ho := (mem_filter.mp hp).1
  have pf := mem_of_mem_erase ho
  have pr := Nat.prime_of_mem_primeFactors pf
  have ne := ne_of_mem_erase ho
  have n3 : p≠3 := by rintro rfl; exact no3 (Nat.dvd_of_mem_primeFactors pf)
  have n4 : p≠4 := by rintro rfl; norm_num at pr
  have := pr.two_le
  omega

theorem upper {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) {s C : ℚ}
    (budget : mass (shared n) ≤ s) (sl : s/5 < 1) (ab : SparseState.abund (nodes n) ≤ C) :
    2 ≤ (1025/1024)*C*(1/(1-s/5)) := by
  let W (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  have rep : (∑ p∈shared n,W p) ≤ s/5 := by
    have le : (∑ p∈shared n,W p) ≤ ∑ p∈shared n,(1/5:ℚ)*(1/(p:ℚ)) := by
      apply sum_le_sum
      intro p hp
      have pq : (5:ℚ) ≤ p := by exact_mod_cast five no3 hp
      have exp := twice hn hp
      have pw := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ p) exp
      have ge : (5:ℚ)*p ≤ (p:ℚ)^n.factorization p := by nlinarith [mul_le_mul_of_nonneg_right pq (by linarith : (0:ℚ) ≤ p)]
      dsimp [W]
      calc 1/(p:ℚ)^n.factorization p  ≤  1/(5*p) := one_div_le_one_div_of_le (by positivity) ge
           _ = _ := by ring
    rw [←mul_sum] at le
    change _  ≤  (1/5)*mass (shared n) at le
    linarith
  have wb := HarmonicPressure.small_weights (shared n) W (fun p => by dsimp [W]; positivity) _ rep sl
  have a := lower_bound hn (NoSingleRepeat.repeated_iff hn.2.ne') no3
  rw [←fact2_eq] at a
  have bin : 1+W 2 ≤ 1025/1024 := by
    have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 10 ≤ n.factorization 2 by omega)
    norm_num at pw
    dsimp [W]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1024) pw]
  have cs : clean n⊆O n := sdiff_subset
  have ab' : (∏ p∈clean n,(1+W p))=SparseState.abund (nodes n) := by
    unfold SparseState.abund nodes
    rw [prod_image (ComponentModel.inject.mono cs)]
    simp only [X,Nat.cast_pow,W]
  have ss : shared n⊆O n := filter_subset _ _
  have eq := weight_eq hn
  change (1+W 2)*(∏ p∈O n,(1+W p))=2 at eq
  rw [←prod_sdiff (f:=fun p => 1+W p) ss] at eq
  change (1+W 2)*((∏ p∈clean n,(1+W p))*(∏ p∈shared n,(1+W p)))=2 at eq
  rw [ab',←mul_assoc] at eq
  have positive : 0 ≤ SparseState.abund (nodes n) := by unfold SparseState.abund; positivity
  have c0 : 0 ≤ C := positive.trans ab
  rw [←eq]
  exact mul_le_mul (mul_le_mul bin ab positive (by norm_num)) wb
    (prod_nonneg (fun p _ => by dsimp [W]; positivity)) (by positivity)

theorem reciprocal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (5:ℚ)/32 < mass (shared n) := by
  by_contra! small
  obtain ⟨L,sub,terminal,paths⟩ := forest hn
  have cap := SplitRoots.bound (R:=shared n) (L:=L) (fun q hq => by
    obtain ⟨big,res,odd⟩ := residue hn no3 (SplitModel.subset (sub hq))
    exact ⟨big,res,odd,terminal q hq⟩) small
  have total := upper hn no3 small (by norm_num) (paths.trans cap)
  norm_num at total

theorem two_shared {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) : 2 ≤ (shared n).card := by
  by_contra! few
  have large := reciprocal hn no3
  have nonempty : (shared n).Nonempty := by
    by_contra! empty
    change (5:ℚ)/32 < mass (shared n) at large
    rw [empty] at large
    norm_num [mass] at large
  obtain ⟨z,hz⟩ := nonempty
  have only p (hp : p∈shared n) : p=z := card_le_one.mp (by omega : (shared n).card ≤ 1) p hp z hz
  have eq : shared n={z} := Subset.antisymm (fun p hp => mem_singleton.mpr (only p hp)) (singleton_subset_iff.mpr hz)
  rw [eq] at large
  simp only [mass,sum_singleton] at large
  have lo := five no3 hz
  have b : z < 7 := by
    by_contra! big
    have zq : (7:ℚ) ≤ z := by exact_mod_cast big
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 7) zq]
  have prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hz).1)
  have z5 : z=5 := by interval_cases z <;> first | rfl | norm_num at prime
  subst z
  obtain ⟨L,sub,terminal,paths⟩ := forest hn
  have roots := ForestRoots.roots_bound (z:=5) (by decide) (by decide) L (fun q hq => by
    obtain ⟨big,res,odd⟩ := residue hn no3 (SplitModel.subset (sub hq))
    obtain ⟨k,hk⟩ := odd
    have even : 2∣q+1 := by omega
    refine ⟨big,res,(q+1).factorization 2,(q+1).factorization 5,
      Nat.prime_two.factorization_pos_of_dvd (by omega) even,PrimeForest.smooth_pair (by decide) ?_⟩
    intro p pr ne d
    exact only p (terminal q hq p pr ne d))
  have rb : mass (shared n) ≤ 1/5 := by rw [eq]; norm_num [mass]
  have total := upper hn no3 rb (by norm_num) (paths.trans roots)
  norm_num at total

#print axioms reciprocal
#print axioms two_shared
end UnitaryResearch.SplitPressure
