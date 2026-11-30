import Mathlib

open Finset
open scoped BigOperators

namespace SampledBridges

/-- A Boolean connectivity indicator and a mean-zero exploration score.
Centering the indicator at one half gives the factor 1/4. -/
theorem indicator_score_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f z : ι → ℝ) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (hz : (𝔼 i ∈ s, z i) = 0) :
    (𝔼 i ∈ s, f i * z i)^2 ≤ (𝔼 i ∈ s, z i ^ 2) / 4 := by
  have hc : (𝔼 i ∈ s, (f i - 1/2) * z i) = 𝔼 i ∈ s, f i * z i := by
    simp_rw [sub_mul]
    rw [expect_sub_distrib, ← mul_expect, hz, mul_zero, sub_zero]
  have hv : (𝔼 i ∈ s, (f i - 1/2)^2) = 1/4 := by
    calc
      _ = 𝔼 _i ∈ s, (1/4 : ℝ) := expect_congr rfl (by
        intro i hi
        rcases hf i hi with h | h <;> rw [h] <;> norm_num)
      _ = _ := expect_const hs _
  have h := expect_mul_sq_le_sq_mul_sq s (fun i => f i - 1/2) z
  rw [hc, hv] at h
  linarith

end SampledBridges

#print axioms SampledBridges.indicator_score_sq
