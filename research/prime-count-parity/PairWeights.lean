import Mathlib

namespace WindowPairWeights
open Finset
open scoped Classical
noncomputable section

def window (F : Finset ℕ) (h m : ℕ) := F.filter fun p => p ≤ m ∧ m < p+h

def span (s : Finset ℕ) := if ne : s.Nonempty then s.max' ne - s.min' ne else 0

/-- The total number of pairs seen by the sliding windows is at most the sum
of their triangular weights. This works for every finite set of integers. -/
theorem pair_bound (F : Finset ℕ) (h X : ℕ) :
    ∑ m ∈ range X, ((window F h m).card.choose 2) ≤
    ∑ s ∈ F.powersetCard 2, (h - span s) := by
  have count (m : ℕ) : (window F h m).card.choose 2 =
      ∑ s ∈ F.powersetCard 2, if s ⊆ window F h m then 1 else 0 := by
    rw [← Finset.card_filter,← Finset.card_powersetCard]
    congr 1
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun ⟨w,sz⟩ => ⟨⟨w.trans (Finset.filter_subset _ _),sz⟩,w⟩,
      fun ⟨⟨_,sz⟩,w⟩ => ⟨w,sz⟩⟩
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s hs
  have sz := (Finset.mem_powersetCard.mp hs).2
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have sorted : s.min' ne ≤ s.max' ne := s.min'_le _ (s.max'_mem ne)
  rw [← Finset.card_filter,← Finset.card_range (h-span s)]
  apply Finset.card_le_card_of_injOn (fun m => m - s.max' ne)
  · intro m hm
    have sub := (Finset.mem_filter.mp hm).2
    have lo := (Finset.mem_filter.mp (sub (s.max'_mem ne))).2.1
    have hi := (Finset.mem_filter.mp (sub (s.min'_mem ne))).2.2
    apply Finset.mem_range.mpr
    simp only [span,dif_pos ne]
    omega
  · intro x hx y hy eq
    have lowx := (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 (s.max'_mem ne))).2.1
    have lowy := (Finset.mem_filter.mp ((Finset.mem_filter.mp hy).2 (s.max'_mem ne))).2.1
    change x - s.max' ne = y - s.max' ne at eq
    omega

end
end WindowPairWeights
#print axioms WindowPairWeights.pair_bound
