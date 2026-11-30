import MarkedSmooth

/-! Even after discarding any one odd prime, shared suppliers carry a positive
amount of reciprocal mass in every three-free unitary perfect number. -/
namespace UnitaryResearch.SharedTail
open Finset UnitaryResearch.SplitModel UnitaryResearch.SplitPressure UnitaryResearch.ResidueSmooth UnitaryResearch.SparseKernel
set_option maxHeartbeats 2000000

theorem after_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (z : ℕ) :
    (1:ℚ)/90 < mass ((shared n).erase z) := by
  classical
  by_contra! small
  let S := shared n
  let R := S.erase z
  have large := reciprocal hn no3
  have zm : z∈S := by
    by_contra out
    rw [erase_eq_of_notMem (show z∉shared n from out)] at small
    linarith
  have split := add_sum_erase S (fun p : ℕ => (1:ℚ)/p) zm
  change 1/(z:ℚ)+mass R=mass S at split
  have b : z < 7 := by
    by_contra! big
    have zq : (7:ℚ) ≤ z := by exact_mod_cast big
    change (5:ℚ)/32 < mass S at large
    change mass R ≤ 1/90 at small
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 7) zq]
  have zo := (mem_filter.mp zm).1
  have pf := mem_of_mem_erase zo
  have pr := Nat.prime_of_mem_primeFactors pf
  have ne := ne_of_mem_erase zo
  have n3 : z≠3 := by rintro rfl; exact no3 (Nat.dvd_of_mem_primeFactors pf)
  have z5 : z=5 := by interval_cases z <;> first | rfl | omega | norm_num at pr
  subst z
  have budget : mass S ≤ 19/90 := by
    change mass R ≤ 1/90 at small
    norm_num at split
    linarith
  obtain ⟨L,sub,closed,paths⟩ := forest hn
  let hit (q : ℕ) := ∃ r∈R,r∣q+1
  let T := L.filter hit
  let V := L.filter (fun q => ¬hit q)
  have data q (hq : q∈L) := residue hn no3 (SplitModel.subset (sub hq))
  have charge := MarkedSmooth.terminal (L:=T) (R:=R) (S:=S)
    (fun q hq => by have hl := (mem_filter.mp hq).1; exact ⟨(data q hl).2.2,(data q hl).2.1,closed q hl⟩)
    (fun q hq => by
      obtain ⟨r,hr,d⟩ := (mem_filter.mp hq).2
      have ro := (mem_filter.mp (mem_of_mem_erase hr)).1
      exact ⟨r,hr,Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro),ne_of_mem_erase ro,d⟩)
    budget (by norm_num) small
  have ct := ForestGeometry.union_product (L:=T) (fun q hq => by have := (data q (mem_filter.mp hq).1).1; omega)
    (4/213) (charge.trans (by norm_num)) (by norm_num)
  have cv := ForestRoots.roots_bound (z:=5) (by decide) (by decide) V (fun q hq => by
    obtain ⟨hl,out⟩ := mem_filter.mp hq
    obtain ⟨big,res,odd⟩ := data q hl
    obtain ⟨k,hk⟩ := odd
    have even : 2∣q+1 := by omega
    refine ⟨big,res,(q+1).factorization 2,(q+1).factorization 5,
      Nat.prime_two.factorization_pos_of_dvd (by omega) even,PrimeForest.smooth_pair (by decide) ?_⟩
    intro p pr ne d
    by_contra nz
    exact out ⟨p,mem_erase.mpr ⟨nz,closed q hl p pr ne d⟩,d⟩)
  have limit : (∏ q∈L,weight q)  ≤  (213/209)*((151/100)*(36/29)) := by
    rw [←prod_filter_mul_prod_filter_not L hit]
    change (∏ q∈T,weight q)*(∏ q∈V,weight q) ≤ _
    exact mul_le_mul (ct.trans (by norm_num)) cv (prod_nonneg (fun q hq => by
      have lo : (7:ℚ) ≤ q := by exact_mod_cast (data q (mem_filter.mp hq).1).1
      unfold weight; apply div_nonneg <;> linarith)) (by norm_num)
  have total := upper hn no3 budget (by norm_num) (paths.trans limit)
  norm_num at total

#print axioms after_one
end UnitaryResearch.SharedTail
