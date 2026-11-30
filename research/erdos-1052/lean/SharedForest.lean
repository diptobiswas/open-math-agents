import SharedProjection

/-! Bound all remaining odd prime-power components after an initial set
has been fixed. Every remaining chain ends at a power of two minus one
or at a distinct available component of the prefix. -/
namespace UnitaryResearch.SharedForest
open Finset UnitaryResearch.SplitModel UnitaryResearch.SharedProjection UnitaryResearch.ComponentModel UnitaryResearch.SparseKernel
open UnitaryResearch.SparseState (abund)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_anti B_step one_add_le_B)
set_option maxHeartbeats 2000000

theorem tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : Thin n) {A F : Finset ℕ}
    (asub : A⊆nodes n) (fsub : F⊆A)
    (free : ∀ q∈nodes n\A,∀ c∈A,c∣q+1 → c∈F) {H : ℕ} (big : 4≤H)
    (low : ∀ q∈nodes n\A,H≤q) :
    abund (nodes n\A) ≤ (weight H ^ F.card * (((H:ℚ)+1)/(H-3)))*(1/(1-2*eps/(1-eps))) := by
  classical
  have bigQ : (4:ℚ)≤H := by exact_mod_cast big
  let S := nodes n\A
  let link (q c : ℕ) := c∈S ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have zero : 0∉S := fun hh => by have := (component (SplitModel.subset (mem_sdiff.mp hh).1)).2.2; omega
  have gs q (mem : g q∈S) : link q (g q) := by
    by_cases hit : ∃ c,link q c
    · simpa [g,dif_pos hit] using hit.choose_spec
    · simp [g,hit,zero] at mem
  have stop q (out : g q∉S) : ¬∃ c,link q c := by
    intro hit
    exact out (by simpa [g,hit] using hit.choose_spec.1)
  let L := S.filter (fun q => g q∉S)
  have base q (hq : q∈S) := (component (SplitModel.subset (mem_sdiff.mp hq).1)).2.2
  have path : abund S ≤ ∏ q∈L,weight q := by
    apply path_bound g weight S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q hq mem
      have := (gs q mem).2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent (mem_sdiff.mp mem).1 (SplitModel.subset (mem_sdiff.mp hq).1) (SplitModel.subset (mem_sdiff.mp hr).1)
        (gs q mem).2.1 (eq ▸ (gs r (eq ▸ mem)).2.1)
    · exact fun q hq => one_add_le_B (by have := base q hq; omega)
    · exact fun q _ mem => B_step (by have := base _ mem; omega) (gs q mem).2.2
  let used (q : ℕ) := ∃ c∈F,c∣q+1
  let U := L.filter used
  let B := L.filter (fun q => ¬used q)
  have bigq q (hq : q∈L) := low q (mem_filter.mp hq).1
  have w0 q (hq : q∈L) : 0≤weight q := by
    have hh : (H:ℚ)≤q := by exact_mod_cast bigq q hq
    dsimp [weight]; exact div_nonneg (by positivity) (by linarith)
  have usedcap : (∏ q∈U,weight q) ≤ weight H ^ F.card := by
    let tag q := if hit : used q then hit.choose else 0
    have spec q (hq : q∈U) : tag q∈F ∧ tag q∣q+1 := by
      have hit := (mem_filter.mp hq).2
      simpa [tag,hit] using hit.choose_spec
    have cnt : U.card≤F.card := by
      apply card_le_card_of_injOn tag (fun q hq => (spec q hq).1)
      intro q hq r hr e
      exact unique_parent (asub (fsub (spec q hq).1)) (SplitModel.subset (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
        (SplitModel.subset (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1) (spec q hq).2 (e ▸ (spec r hr).2)
    calc _ ≤ ∏ _q∈U,weight H := prod_le_prod (fun _ hq => w0 _ (mem_filter.mp hq).1)
            (fun _ hq => B_anti (by omega) (bigq _ (mem_filter.mp hq).1))
         _ ≤ _ := by
           rw [prod_const]
           apply pow_le_pow_right₀ _ cnt
           dsimp [weight]; apply (one_le_div (by linarith)).mpr; linarith
  have smooth q (hq : q∈B) r (pr : r.Prime) (ne : r≠2) (dv : r∣q+1) : r∈shared n := by
    obtain ⟨hl,no⟩ := mem_filter.mp hq
    obtain ⟨hs,out⟩ := mem_filter.mp hl
    by_contra bad
    obtain ⟨cn,cd,cl⟩ := SplitModel.child hn (SplitModel.subset (mem_sdiff.mp hs).1) pr ne dv bad
    by_cases ha : X n r∈A
    · exact no ⟨_,free q hs _ ha cd,cd⟩
    · exact stop q out ⟨_,mem_sdiff.mpr ⟨cn,ha⟩,cd,cl⟩
  let touches (q : ℕ) := ∃ r∈shared n,r∣q+1
  let M := B.filter touches
  let N := B.filter (fun q => ¬touches q)
  have bin : (∏ q∈N,weight q) ≤ ((H:ℚ)+1)/(H-3) := by
    apply binary_tail big
    intro q hq
    obtain ⟨hb,no⟩ := mem_filter.mp hq
    refine ⟨bigq q (mem_filter.mp hb).1,(q+1).factorization 2,SmoothMass.lone_two (by omega) ?_⟩
    intro p pr dv
    by_contra ne
    exact no ⟨p,smooth q hb p pr ne dv,dv⟩
  have mixed := SharedProjection.mixed small M (fun q hq => by
    have hb := (mem_filter.mp hq).1
    have hl := (mem_filter.mp hb).1
    have hnode := SplitModel.subset (mem_sdiff.mp (mem_filter.mp hl).1).1
    exact ⟨(component hnode).1,by have := bigq q hl; omega,smooth q hb⟩) (fun q hq => (mem_filter.mp hq).2)
  have bin0 : (0:ℚ)≤((H:ℚ)+1)/(H-3) := div_nonneg (by positivity) (by linarith)
  have used0 : (0:ℚ)≤weight H^F.card := pow_nonneg (by dsimp [weight]; apply div_nonneg (by positivity); linarith) _
  have n0 : 0≤∏ q∈N,weight q := prod_nonneg (fun q hq => w0 q (mem_filter.mp (mem_filter.mp hq).1).1)
  have b0 : 0≤∏ q∈B,weight q := prod_nonneg (fun q hq => w0 q (mem_filter.mp hq).1)
  have m0 : (0:ℚ)≤1/(1-2*eps/(1-eps)) := by norm_num [eps,K]
  have combined := mul_le_mul mixed bin n0 m0
  rw [←prod_filter_mul_prod_filter_not B touches] at b0
  apply path.trans
  rw [←prod_filter_mul_prod_filter_not L used]
  change (∏ q∈U,weight q)*(∏ q∈B,weight q)≤_
  rw [←prod_filter_mul_prod_filter_not B touches]
  exact (mul_le_mul usedcap combined b0 used0).trans_eq (by ring)

#print axioms tail
end UnitaryResearch.SharedForest
