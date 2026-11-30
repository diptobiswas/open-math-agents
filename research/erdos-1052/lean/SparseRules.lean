import SparseTransitions

/-! Soundness of the certificate rows. A true prime always survives the
proper-divisor filter used to shrink the successor list. -/
namespace UnitaryResearch.SparseRules
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.PrimeForest

theorem step {n : ℕ} (h : TestFamily n) {A F : List ℕ} {t : ℕ} (st : State n A F t)
    (H M : ℕ) (ds children : List ℕ)
    (four : 4≤H) (cut : H≤cutoff) (cap : H<2^M) (gap : ceiling A F H<2)
    (valid : (nexts F t H M).all (fun p => children.contains p || hits p ds)=true)
    (cont : ∀ p∈children, State n (p::A) (newFree p F) (p+1) → False) : False := by
  obtain ⟨p,mem,lt,least⟩ := next_prime h st H four gap
  have list := enumerated h st mem least lt cut cap
  have ok := List.all_eq_true.mp valid p list
  have prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp mem).1).1)
  rcases Bool.or_eq_true_iff.mp ok with yes | bad
  · exact cont p (List.contains_iff_mem.mp yes) (descend h st mem least)
  · exact composite_of_hits bad prime

#print axioms step
end UnitaryResearch.SparseRules
