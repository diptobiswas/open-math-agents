import Mathlib

namespace MarkedPrimeIndices
open Finset
open scoped Classical
noncomputable section

/-- An arbitrary choice of marked prime indices. The interval (lo,hi]
contains the indices of the primes in the window. -/
theorem local_bound (chosen : Set ℕ) (lo hi : ℕ) (ordered : lo ≤ hi) :
    ((Ioc lo hi).filter (· ∈ chosen)).card + (if 3 ≤ hi-lo then 1 else 0) ≤
      (if hi∈chosen then 1 else 0) + (hi-lo).choose 2 := by
  by_cases zero : lo=hi
  · subst hi
    simp
  have strict : lo < hi := by omega
  have removed : ((Ioc lo hi).filter (· ∈ chosen)).card ≤
      (hi-lo-1) + (if hi ∈ chosen then 1 else 0) := by
    by_cases last : hi ∈ chosen
    · have bound := Finset.card_filter_le (Ioc lo hi) (· ∈ chosen)
      rw [Nat.card_Ioc] at bound
      rw [if_pos last]
      omega
    · rw [if_neg last,add_zero]
      have sub : (Ioc lo hi).filter (· ∈ chosen) ⊆ Ioo lo hi := by
        intro x hx
        obtain ⟨pair,marked⟩ := Finset.mem_filter.mp hx
        obtain ⟨lower,upper⟩ := Finset.mem_Ioc.mp pair
        exact Finset.mem_Ioo.mpr ⟨lower,lt_of_le_of_ne upper (fun eq => last (eq ▸ marked))⟩
      exact (Finset.card_le_card sub).trans (by rw [Nat.card_Ioo])
  by_cases large : 3 ≤ hi-lo
  · have h := Nat.mul_le_mul_left (hi-lo) (show 2 ≤ hi-lo-1 by omega)
    rw [if_pos large,Nat.choose_two_right]
    omega
  · rw [if_neg large,add_zero]
    obtain one|two : hi-lo=1 ∨ hi-lo=2 := by omega
    · simp [one] at removed ⊢
      exact removed
    · rw [two] at removed ⊢
      norm_num at removed ⊢
      omega

end
end MarkedPrimeIndices
#print axioms MarkedPrimeIndices.local_bound
