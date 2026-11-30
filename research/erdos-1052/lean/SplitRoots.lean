import ResidueSmooth
import SplitModel

/-! Control the terminal weights in the clean prime-power forest by the shared odd primes. -/
namespace UnitaryResearch.SplitRoots
open Finset UnitaryResearch.ResidueSmooth UnitaryResearch.SparseKernel
set_option maxHeartbeats 2500000

theorem pure {M : Finset ℕ} (spec : ∀ q∈M,7 ≤ q ∧ q%3=1 ∧ ∃ v : ℕ,q+1=2^v) :
    (∏ q∈M,weight q) ≤ 16/11 := by
  let U := M.erase 7
  have row q (hq : q∈U) : ∃ i : ℕ,q+1=32*4^i := by
    obtain ⟨ne,hm⟩ := mem_erase.mp hq
    obtain ⟨lo,res,v,eq⟩ := spec q hm
    have modq : (q+1)%3=2 := by omega
    rw [eq,binary_mod] at modq
    have odd : ¬v%2=0 := by intro z; simp [z] at modq
    have five : 5 ≤ v := by
      by_contra! lt
      interval_cases v <;> norm_num at eq <;> omega
    have e : v=2*((v-5)/2)+5 := by omega
    refine ⟨(v-5)/2,?_⟩
    conv_lhs => rw [eq,e,pow_add,pow_mul]
    ring
  have sum := ray U 32 (by decide) row
  have cap := ForestGeometry.union_product (L:=U) (fun q hq => by have := (spec q (mem_of_mem_erase hq)).1; omega)
    (1/12) (sum.trans (by norm_num)) (by norm_num)
  have nonneg : 0 ≤ ∏ q∈U, weight q := prod_nonneg (fun q hq => by
    have b : (7:ℚ) ≤ q := by exact_mod_cast (spec q (mem_of_mem_erase hq)).1
    unfold weight; apply div_nonneg <;> linarith)
  change (∏ q∈U,weight q) ≤ _ at cap
  by_cases seven : 7∈M
  · rw [←mul_prod_erase M weight seven]
    change weight 7*(∏ q∈U,weight q) ≤ _
    norm_num [weight] at cap ⊢
    linarith
  · have eq : U=M := erase_eq_of_notMem seven
    rw [←eq]
    exact cap.trans (by norm_num)

theorem bound {R L : Finset ℕ}
    (data : ∀ q∈L,7 ≤ q ∧ q%3=1 ∧ Odd q ∧ ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈R)
    (budget : mass R ≤ 5/32) :
    (∏ q∈L,weight q) ≤ (16/11)*(81/61) := by
  classical
  have part (q : ℕ) : ∃ m : ℕ,Odd m ∧ ∃ v : ℕ,q+1=2^v*m := by
    obtain ⟨v,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1≠0 by omega)
    exact ⟨m,odd,v,eq⟩
  let m (q : ℕ) := (part q).choose
  have mdata q := (part q).choose_spec
  let M := L.filter (fun q => m q=1)
  let U := L.filter (fun q => ¬m q=1)
  let N := L.sup id+1
  let A := (smooth R N).erase 1
  have props q (hq : q∈L) : Odd (m q) ∧ ∃ v : ℕ,1 ≤ v ∧ q+1=2^v*m q := by
    obtain ⟨odd,v,eq⟩ := (show Odd (m q) ∧ ∃ v : ℕ,q+1=2^v*m q from mdata q)
    refine ⟨odd,v,?_,eq⟩
    by_contra! zero
    rw [show v=0 by omega,pow_zero,one_mul] at eq
    obtain ⟨j,hj⟩ := (data q hq).2.2.1
    obtain ⟨k,hk⟩ := odd
    omega
  have tag q (hq : q∈U) : m q∈A := by
    obtain ⟨hl,ne⟩ := mem_filter.mp hq
    obtain ⟨odd,v,_,eq⟩ := props q hl
    have d : m q∣q+1 := eq ▸ dvd_mul_left _ _
    have lo : 1 ≤ m q := odd.pos
    have hi := Nat.le_of_dvd (by omega : 0 < q+1) d
    have lim : q ≤ L.sup id := le_sup (f:=id) hl
    refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by dsimp [N]; omega⟩,?_⟩⟩
    intro r hr
    have dvd := Nat.dvd_of_mem_primeFactors hr
    exact (data q hl).2.2.2 r (Nat.prime_of_mem_primeFactors hr) (by rintro rfl; exact odd.not_two_dvd_nat dvd) (dvd.trans d)
  have sb := smooth_bound (N:=N) (show 1 ≤ N by dsimp [N]; omega) budget (by norm_num)
  have mixed : (∑ q∈U,(2:ℚ)/(q+1)) ≤ 20/81 := by
    rw [←sum_fiberwise_of_maps_to tag]
    have estimate z (hz : z∈A) : (∑ q∈U.filter (fun q => m q=z),(2:ℚ)/(q+1)) ≤ (4/3)*(1/(z:ℚ)) := by
      have zp : 0 < z := (mem_Icc.mp (mem_filter.mp (mem_of_mem_erase hz)).1).1
      apply by_odd_part _ z zp
      intro q hq
      obtain ⟨hu,ez⟩ := mem_filter.mp hq
      have hl := (mem_filter.mp hu).1
      exact ⟨(data q hl).2.1,ez ▸ (props q hl).2⟩
    have up := sum_le_sum estimate
    rw [←mul_sum] at up
    change _  ≤  (4/3)*mass A at up
    exact up.trans ((mul_le_mul_of_nonneg_left sb (by norm_num : (0:ℚ) ≤ 4/3)).trans (by norm_num))
  have mu := ForestGeometry.union_product (L:=U) (fun q hq => by have := (data q (mem_filter.mp hq).1).1; omega)
    _ mixed (by norm_num)
  have pm := pure (M:=M) (fun q hq => by
    obtain ⟨hl,e⟩ := mem_filter.mp hq
    obtain ⟨_,v,_,eq⟩ := props q hl
    exact ⟨(data q hl).1,(data q hl).2.1,v,by simpa [e] using eq⟩)
  rw [←prod_filter_mul_prod_filter_not L (fun q => m q=1)]
  change (∏ q∈M,weight q)*(∏ q∈U,weight q) ≤ _
  exact mul_le_mul pm (mu.trans (by norm_num)) (prod_nonneg (fun q hq => by
    have b : (7:ℚ) ≤ q := by exact_mod_cast (data q (mem_filter.mp hq).1).1
    dsimp [weight]; apply div_nonneg <;> linarith)) (by norm_num)

#print axioms pure
#print axioms bound
end UnitaryResearch.SplitRoots
