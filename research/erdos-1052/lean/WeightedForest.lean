import OddNine
/-! Individual chain bounds can exploit forbidden prime powers in a residue class. -/
namespace UnitaryResearch.WeightedForest
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth UnitaryResearch.SparseKernel UnitaryResearch.AllNodes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_step one_add_le_B)
set_option maxHeartbeats 1400000
theorem forestOn (β : ℕ → ℚ) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ} (sub : S ⊆ P n)
    (single : ∀ q∈S,1+1/(q:ℚ)≤β q)
    (move : ∀ q∈S,∀ c∈S,c∣q+1 → 2*c≤q+1 → (1+1/(c:ℚ))*β q≤β c)
    (shut : ∀ {q r : ℕ},q∈S → r.Prime → r≠2 → r∣q+1 → r∉shared n → X n r∈nodes n → X n r∈S) :
    ∃ L⊆S,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund S≤∏ q∈L,β q := by
  classical
  let link (q c : ℕ) := c∈S ∧ c∈nodes n ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have base q (hq : q∈S) := (component (sub hq)).2.2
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
      obtain ⟨hc,cd,cl⟩ := child hn (sub hs) pr ne dv out
      exact ⟨_,shut hs pr ne dv out hc,hc,cd,cl⟩
    exact abs (by simpa [g,dif_pos h] using h.choose_spec.1)
  · apply path_bound g β S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q _ mem
      have := (gs q mem).2.2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent (gs q mem).2.1 (sub hq) (sub hr) (gs q mem).2.2.1 (eq ▸ (gs r (eq ▸ mem)).2.2.1)
    · exact single
    · exact fun q hq mem => move q hq _ mem (gs q mem).2.2.1 (gs q mem).2.2.2


theorem oddForest (β : ℕ → ℚ) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2)) (out : 3∉shared n)
    (single : ∀ q∈withoutThree n,1+1/(q:ℚ)≤β q)
    (move : ∀ q∈withoutThree n,∀ c∈withoutThree n,c∣q+1 → 2*c≤q+1 → (1+1/(c:ℚ))*β q≤β c) :
    ∃ L⊆withoutThree n,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund (withoutThree n)≤∏ q∈L,β q := by
  obtain ⟨c,miss⟩ := OddPressure.absent hn odd out
  apply forestOn β hn (erase_subset _ _) single move
  intro q r hq pr ne dv _ mem
  apply mem_erase.mpr
  refine ⟨?_,SplitModel.subset mem⟩
  intro eq
  obtain ⟨w,hw,hwq⟩ := mem_image.mp (mem_of_mem_erase hq)
  have hshift : q+1=1+X n w := by omega
  have rd := (pr.dvd_mul.mp (dv.trans (hshift ▸ SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hw)))).resolve_left
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have eqr := inject (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,rd,hn.2.ne'⟩⟩) (mem_sdiff.mp c).1 eq
  exact miss q (mem_of_mem_erase hq) (eqr ▸ dv)


#print axioms oddForest
end UnitaryResearch.WeightedForest
