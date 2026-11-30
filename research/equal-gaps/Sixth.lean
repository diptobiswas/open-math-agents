import OMAReductions.R_oeis_a070931_R1
import Mathlib.Tactic

open OMA.S_oeis_a070931

theorem OMA.solution : OMA.R_oeis_a070931_R1.H2 := by
  intro t ht
  constructor
  · exact one_le_pow₀ ht
  have hc : minCube (t^6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^3 - ((t^6 : ℕ) : ℤ)^2 = v})
    exact ⟨(t:ℤ)^4,by push_cast; ring⟩
  have hs : minSquare (t^6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply csInf_le' (s := {v : ℕ | ∃ x : ℤ, x^2 - ((t^6 : ℕ) : ℤ)^3 = v})
    exact ⟨(t:ℤ)^9,by push_cast; ring⟩
  exact hc.trans hs.symm
