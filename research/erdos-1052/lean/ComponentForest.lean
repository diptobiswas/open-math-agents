import ComponentModel

/-! Bound all remaining odd prime-power components after an initial set
has been fixed. Every remaining chain ends at a power of two minus one
or at a distinct available component of the prefix. -/
namespace UnitaryResearch.ComponentForest
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SparseKernel
open UnitaryResearch.SparseState (abund)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_anti B_step one_add_le_B)
set_option maxHeartbeats 2000000

theorem tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : Single n) {A F : Finset ℕ}
    (asub : A⊆P n) (fsub : F⊆A)
    (free : ∀ q∈P n\A,∀ c∈A,c∣q+1 → c∈F) {H : ℕ} (big : 4≤H)
    (low : ∀ q∈P n\A,H≤q) :
    abund (P n\A) ≤ weight H ^ F.card * (((H:ℚ)+1)/(H-3)) := by
  classical
  have bigQ : (4:ℚ)≤H := by exact_mod_cast big
  let S := P n\A
  let link (q c : ℕ) := c∈S ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have zero : 0∉S := fun hh => by have := (component (mem_sdiff.mp hh).1).2.2; omega
  have gs q (mem : g q∈S) : link q (g q) := by
    by_cases hit : ∃ c,link q c
    · simpa [g,dif_pos hit] using hit.choose_spec
    · simp [g,hit,zero] at mem
  have stop q (out : g q∉S) : ¬∃ c,link q c := by
    intro hit
    exact out (by simpa [g,hit] using hit.choose_spec.1)
  let L := S.filter (fun q => g q∉S)
  have base q (hq : q∈S) := (component (mem_sdiff.mp hq).1).2.2
  have path : abund S ≤ ∏ q∈L,weight q := by
    apply path_bound g weight S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q hq mem
      have := (gs q mem).2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique single (mem_sdiff.mp mem).1 (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1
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
      exact unique single (asub (fsub (spec q hq).1)) (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1 (spec q hq).2 (e ▸ (spec r hr).2)
    calc _ ≤ ∏ _q∈U,weight H := prod_le_prod (fun _ hq => w0 _ (mem_filter.mp hq).1)
            (fun _ hq => B_anti (by omega) (bigq _ (mem_filter.mp hq).1))
         _ ≤ _ := by
           rw [prod_const]
           apply pow_le_pow_right₀ _ cnt
           dsimp [weight]; apply (one_le_div (by linarith)).mpr; linarith
  have bin : (∏ q∈B,weight q) ≤ ((H:ℚ)+1)/(H-3) := by
    apply binary_tail big
    intro q hq
    obtain ⟨hl,no⟩ := mem_filter.mp hq
    obtain ⟨hs,out⟩ := mem_filter.mp hl
    obtain ⟨C,cs,v,_,eq,child⟩ := parts hn single (mem_sdiff.mp hs).1
    have empty : C=∅ := eq_empty_iff_forall_notMem.mpr (fun c hc => by
      by_cases ha : c∈A
      · exact no ⟨c,free q hs c ha (child c hc).1,(child c hc).1⟩
      · exact stop q out ⟨c,mem_sdiff.mpr ⟨cs hc,ha⟩,child c hc⟩)
    exact ⟨bigq q hl,v,by simpa [empty] using eq⟩
  apply path.trans
  rw [←prod_filter_mul_prod_filter_not L used]
  exact mul_le_mul usedcap bin (prod_nonneg (fun q hq => w0 q (mem_filter.mp hq).1))
    (pow_nonneg (by dsimp [weight]; apply div_nonneg (by positivity); linarith) _)

#print axioms tail
end UnitaryResearch.ComponentForest
