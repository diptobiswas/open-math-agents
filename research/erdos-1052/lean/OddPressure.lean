import SplitPressure
import SharedSmallTools
/-! Shared-prime bounds from the unique binary supplier of three. -/
namespace UnitaryResearch.OddPressure
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_step one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 2500000

theorem forestOn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ} (sub : S ⊆ nodes n)
    (shut : ∀ {q r : ℕ},q∈S → r.Prime → r≠2 → r∣q+1 → r∉shared n → X n r∈nodes n → X n r∈S) :
    ∃ L⊆S,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund S≤∏ q∈L,weight q := by
  classical
  let link (q c : ℕ) := c∈S ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have base q (hq : q∈S) := (component (SplitModel.subset (sub hq))).2.2
  have zero : 0∉S := fun h => by have := base _ h; omega
  have gs q (mem : g q∈S) : link q (g q) := by
    by_cases hit : ∃ c,link q c
    · simpa [g,dif_pos hit] using hit.choose_spec
    · simp [g,hit,zero] at mem
  let L := S.filter (fun q => g q∉S)
  refine ⟨L,filter_subset _ _,?_,?_⟩
  · intro q hq r pr ne dv
    obtain ⟨hs,abs⟩ := mem_filter.mp hq
    by_contra out
    have h : ∃ c,link q c := by
      obtain ⟨hc,cd,cl⟩ := child hn (SplitModel.subset (sub hs)) pr ne dv out
      exact ⟨_,shut hs pr ne dv out hc,cd,cl⟩
    exact abs (by simpa [g,dif_pos h] using h.choose_spec.1)
  · apply path_bound g SparseKernel.weight S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q _ mem
      have := (gs q mem).2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent (sub mem) (SplitModel.subset (sub hq)) (SplitModel.subset (sub hr)) (gs q mem).2.1 (eq ▸ (gs r (eq ▸ mem)).2.1)
    · exact fun q hq => one_add_le_B (by have := base q hq; omega)
    · exact fun q _ mem => B_step (by have := base _ mem; omega) (gs q mem).2.2

theorem bound  {R L : Finset ℕ}
    (data : ∀ q∈L,7 ≤ q ∧ q%3=1 ∧ Odd q ∧ ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈R)
    {s : ℚ} (budget : mass R ≤ s) (h : s<1) (hgap : (4/3)*s/(1-s)<1) :
    (∏ q∈L,weight q) ≤ (16/11)*(1/(1-(4/3)*s/(1-s))) := by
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
  have sb := smooth_bound (N:=N) (show 1 ≤ N by dsimp [N]; omega) budget h
  have mixed : (∑ q∈U,(2:ℚ)/(q+1)) ≤ (4/3)*s/(1-s) := by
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
    exact up.trans ((mul_le_mul_of_nonneg_left sb (by norm_num : (0:ℚ) ≤ 4/3)).trans (le_of_eq (by ring)))
  have mu := ForestGeometry.union_product (L:=U) (fun q hq => by have := (data q (mem_filter.mp hq).1).1; omega)
    _ mixed hgap
  have pm := SplitRoots.pure (M:=M) (fun q hq => by
    obtain ⟨hl,e⟩ := mem_filter.mp hq
    obtain ⟨_,v,_,eq⟩ := props q hl
    exact ⟨(data q hl).1,(data q hl).2.1,v,by simpa [e] using eq⟩)
  rw [←prod_filter_mul_prod_filter_not L (fun q => m q=1)]
  change (∏ q∈M,weight q)*(∏ q∈U,weight q) ≤ _
  exact mul_le_mul pm mu (prod_nonneg (fun q hq => by
    have b : (7:ℚ) ≤ q := by exact_mod_cast (data q (mem_filter.mp hq).1).1
    dsimp [weight]; apply div_nonneg <;> linarith)) (by norm_num)


theorem floor {n r K : ℕ} (k : 0<K) (small : mass (shared n) ≤ 1/(K:ℚ)) (hr : r∈shared n) : K ≤ r := by
  have le := single_le_sum (f:=fun p : ℕ => (1:ℚ)/p) (fun p _ => by positivity) hr
  have rp := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hr).1)).pos
  have pos : (0:ℚ) < r := by exact_mod_cast rp
  have bound : (1:ℚ)/r ≤ 1/K := le.trans small
  have kpos : (0:ℚ) < K := by exact_mod_cast k
  have leq := (div_le_div_iff₀ pos kpos).mp bound
  exact_mod_cast (show (K:ℚ)≤r by simpa using leq)

abbrev other (n : ℕ) := (nodes n).erase (X n 3)

theorem absent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2))
    (out : 3∉shared n) : 3∈clean n ∧ ∀ q∈P n, ¬3∣q+1 := by
  have binary : 3∣1+X n 2 := by
    have d := odd.nat_add_dvd_pow_add_pow 2 1
    simpa only [X,one_pow,add_comm] using d
  have h := (Nat.prime_three.dvd_mul.mp (binary.trans (SieveConstraints.shifted_component_dvd hn (two hn)))).resolve_left (by decide)
  have c : 3∈clean n := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn.2.ne'⟩⟩,out⟩
  refine ⟨c,?_⟩
  intro q hq dv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact ne_of_mem_erase hp (one c (mem_of_mem_erase hp) (two hn) (by simpa only [add_comm] using dv) binary)

theorem rest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2)) (out : 3∉shared n) {s : ℚ}
    (budget : mass (shared n) ≤ s) (h : s<1) (hgap : (4/3)*s/(1-s)<1) :
    SparseState.abund (other n) ≤ (16/11)*(1/(1-(4/3)*s/(1-s))) := by
  obtain ⟨c,miss⟩ := absent hn odd out
  obtain ⟨L,sub,term,path⟩ := forestOn hn (S:=other n) (erase_subset _ _) (by
    intro q r hq pr ne dv _ mem
    apply mem_erase.mpr
    refine ⟨?_,mem⟩
    intro eq
    have rn := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp c).1)
    obtain ⟨p,hp,ep⟩ := mem_image.mp mem
    have r3 : r=3 := by
      by_contra diff
      have same : X n r=X n 3 := eq
      have rd := (pr.dvd_mul.mp (dv.trans (by
        obtain ⟨w,hw,hwq⟩ := mem_image.mp (SplitModel.subset (mem_of_mem_erase hq))
        have hshift : q+1=1+X n w := by omega
        exact hshift ▸ SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hw)))).resolve_left (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
      exact diff (inject (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,rd,hn.2.ne'⟩⟩) (mem_sdiff.mp c).1 same)
    exact miss q (SplitModel.subset (mem_of_mem_erase hq)) (r3 ▸ dv))
  apply path.trans (bound (R:=shared n) (L:=L) ?_ budget h hgap)
  intro q hq
  have qo := sub hq
  have qp := SplitModel.subset (mem_of_mem_erase qo)
  have no : ¬3∣q := by
    obtain ⟨p,hp,ep⟩ := mem_image.mp qp
    intro d
    have pd := Nat.prime_three.dvd_of_dvd_pow (show 3∣p^n.factorization p by change 3∣X n p; rwa [ep])
    have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))).mp pd
    exact (ne_of_mem_erase qo) (by rw [←ep,←pe])
  have no' := miss q qp
  have od := (component qp).1
  have lo := (component qp).2.2
  obtain ⟨j,hj⟩ := od
  have res : q%3=1 := by omega
  have high : 7≤q := by by_contra! low; interval_cases q <;> norm_num at * <;> omega
  exact ⟨high,res,⟨j,hj⟩,term q hq⟩

#print axioms rest
end UnitaryResearch.OddPressure
