import ComponentForest
import HarmonicPressure

/-! Isolate precisely those odd prime bases receiving factors from two or more numerators.
Every other base contributes its full prime power as a single child of a unique supplier. -/
namespace UnitaryResearch.SplitModel
open Finset UnitaryResearch.ComponentModel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_step one_add_le_B)
set_option maxHeartbeats 2000000

def suppliers (n r : ℕ) := n.primeFactors.filter (fun p => r∣1+X n p)
def shared (n : ℕ) := (O n).filter (fun r => 1<(suppliers n r).card)
def clean (n : ℕ) := O n \ shared n
def nodes (n : ℕ) := (clean n).image (X n)

theorem one {n r : ℕ} (rc : r∈clean n) {p u : ℕ} (hp : p∈n.primeFactors) (hu : u∈n.primeFactors)
    (dp : r∣1+X n p) (du : r∣1+X n u) : p=u := by
  have le : (suppliers n r).card≤1 := by
    by_contra! gt
    exact (mem_sdiff.mp rc).2 (mem_filter.mpr ⟨(mem_sdiff.mp rc).1,gt⟩)
  exact Finset.card_le_one.mp le p (mem_filter.mpr ⟨hp,dp⟩) u (mem_filter.mpr ⟨hu,du⟩)

theorem twice {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r∈shared n) :
    2≤n.factorization r := by
  obtain ⟨ro,big⟩ := mem_filter.mp hr
  have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro)
  have ne := ne_of_mem_erase ro
  obtain ⟨p,hp,u,hu,diff⟩ := Finset.one_lt_card.mp big
  obtain ⟨pf,dp⟩ := mem_filter.mp hp
  obtain ⟨uf,du⟩ := mem_filter.mp hu
  have sub : ({p,u}:Finset ℕ)⊆n.primeFactors := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro pf uf
  have whole := prod_dvd_prod_of_subset _ _ (fun z => 1+X n z) sub
  rw [prod_pair diff] at whole
  have eq : (∏ z∈n.primeFactors,(1+X n z))=2*n := UnitaryResearch.unitary_product hn
  rw [eq] at whole
  have pow : r^2∣2*n := by simpa only [pow_two] using (mul_dvd_mul dp du).trans whole
  have le := (pr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mp pow
  rwa [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)),zero_add] at le

theorem child {n r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q∈P n)
    (pr : r.Prime) (ne : r≠2) (dv : r∣q+1) (out : r∉shared n) :
    X n r∈nodes n ∧ X n r∣q+1 ∧ 2*X n r≤q+1 := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hq
  have pf := mem_of_mem_erase hp
  have shift : 1+X n p=q+1 := by omega
  have hit := (pr.dvd_mul.mp ((shift ▸ dv).trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have ro : r∈O n := mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,hit,hn.2.ne'⟩⟩
  have rc : r∈clean n := mem_sdiff.mpr ⟨ro,out⟩
  have total := congrArg (fun v : ℕ => v.factorization r) (UnitaryResearch.unitary_product hn)
  change (∏ u∈n.primeFactors,(1+X n u)).factorization r=(2*n).factorization r at total
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)),zero_add] at total
  have e : n.factorization r=(q+1).factorization r := by
    rw [←total,←shift]
    exact sum_eq_single_of_mem p pf (fun u hu diff => Nat.factorization_eq_zero_of_not_dvd
      (fun du => diff (one rc hu pf du (shift ▸ dv))))
  have div : X n r∣q+1 := by rw [X,e]; exact Nat.ordProj_dvd _ _
  have ev : 2∣q+1 := by obtain ⟨k,hk⟩ := (component hq).1; omega
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr ((pr.odd_of_ne_two ne).pow (n:=n.factorization r)).not_two_dvd_nat
  exact ⟨mem_image.mpr ⟨r,rc,rfl⟩,div,Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd ev div)⟩

theorem subset {n : ℕ} : nodes n ⊆ P n := image_subset_image sdiff_subset

theorem unique_parent {n c p u : ℕ} (hc : c∈nodes n) (hp : p∈P n) (hu : u∈P n)
    (d : c∣p+1) (e : c∣u+1) : p=u := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  have dv : r∣X n r := dvd_pow_self r (by have := fact_pos (mem_of_mem_erase (mem_sdiff.mp hr).1); omega)
  exact congrArg (X n) (one hr (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    (by rw [add_comm]; exact dv.trans d) (by rw [add_comm]; exact dv.trans e))

theorem forest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ L⊆nodes n,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund (nodes n)≤∏ q∈L,SparseKernel.weight q := by
  classical
  let S := nodes n
  let link (q c : ℕ) := c∈S ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have base q (hq : q∈S) := (component (subset hq)).2.2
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
    have h : ∃ c,link q c := ⟨_,child hn (subset hs) pr ne dv out⟩
    exact abs (by simpa [g,dif_pos h] using h.choose_spec.1)
  · apply path_bound g SparseKernel.weight S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q _ mem
      have := (gs q mem).2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent mem (subset hq) (subset hr) (gs q mem).2.1 (eq ▸ (gs r (eq ▸ mem)).2.1)
    · exact fun q hq => one_add_le_B (by have := base q hq; omega)
    · exact fun q _ mem => B_step (by have := base _ mem; omega) (gs q mem).2.2

#print axioms twice
#print axioms forest
end UnitaryResearch.SplitModel
