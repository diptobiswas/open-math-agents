import SparseRules

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r475 {n : ℕ} (h : TestFamily n) (st : State n [7] [7] 8) : False := by
  apply step h st 12 4 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r474 {n : ℕ} (h : TestFamily n) (st : State n [11,3] [11] 12) : False := by
  apply step h st 20 5 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r473 {n : ℕ} (h : TestFamily n) (st : State n [31,23,7,3] [31,23,7] 32) : False := by
  apply step h st 52 6 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r472 {n : ℕ} (h : TestFamily n) (st : State n [23,7,3] [23,7] 24) : False := by
  apply step h st 36 6 [3] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r473 h child

theorem r471 {n : ℕ} (h : TestFamily n) (st : State n [61,47,31,13,7,3] [61,47,13] 62) : False := by
  apply step h st 79 7 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r470 {n : ℕ} (h : TestFamily n) (st : State n [47,31,13,7,3] [47,31,13] 48) : False := by
  apply step h st 70 7 [3] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r471 h child

theorem r469 {n : ℕ} (h : TestFamily n) (st : State n [31,13,7,3] [31,13,3] 32) : False := by
  apply step h st 61 6 [3] [47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r470 h child

theorem r468 {n : ℕ} (h : TestFamily n) (st : State n [61,31,23,13,7,3] [61,23,13] 62) : False := by
  apply step h st 94 7 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r467 {n : ℕ} (h : TestFamily n) (st : State n [31,23,13,7,3] [31,23,13] 32) : False := by
  apply step h st 82 7 [3] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r468 h child

theorem r466 {n : ℕ} (h : TestFamily n) (st : State n [23,13,7,3] [23,13] 24) : False := by
  apply step h st 53 6 [3,5] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r467 h child

theorem r465 {n : ℕ} (h : TestFamily n) (st : State n [13,7,3] [13,3] 14) : False := by
  apply step h st 41 6 [3,5] [23,31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r466 h child
  · subst p
    exact r469 h child

theorem r464 {n : ℕ} (h : TestFamily n) (st : State n [43,11,7,3] [43,7] 44) : False := by
  apply step h st 50 6 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r463 {n : ℕ} (h : TestFamily n) (st : State n [61,31,11,7,3] [61,11,7] 62) : False := by
  apply step h st 74 7 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r462 {n : ℕ} (h : TestFamily n) (st : State n [61,43,31,11,7,3] [61,43,7] 62) : False := by
  apply step h st 89 7 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r461 {n : ℕ} (h : TestFamily n) (st : State n [43,31,11,7,3] [43,31,7] 44) : False := by
  apply step h st 78 7 [3,5] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r462 h child

theorem r460 {n : ℕ} (h : TestFamily n) (st : State n [31,11,7,3] [31,11,7] 32) : False := by
  apply step h st 66 7 [3,5] [43,61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r461 h child
  · subst p
    exact r463 h child

theorem r459 {n : ℕ} (h : TestFamily n) (st : State n [43,13,11,7,3] [43,13] 44) : False := by
  apply step h st 92 7 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r458 {n : ℕ} (h : TestFamily n) (st : State n [127,103,31,13,11,7,3] [127,103,31,11] 128) : False := by
  apply step h st 196 8 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r457 {n : ℕ} (h : TestFamily n) (st : State n [103,31,13,11,7,3] [103,31,11] 104) : False := by
  apply step h st 145 8 [3] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r458 h child

theorem r456 {n : ℕ} (h : TestFamily n) (st : State n [127,61,31,13,11,7,3] [127,61,13,11] 128) : False := by
  apply step h st 219 8 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r455 {n : ℕ} (h : TestFamily n) (st : State n [127,103,61,31,13,11,7,3] [127,103,61,11] 128) : False := by
  apply step h st 266 9 [3,5,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r454 {n : ℕ} (h : TestFamily n) (st : State n [103,61,31,13,11,7,3] [103,61,11] 104) : False := by
  apply step h st 189 8 [5,11] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r455 h child

theorem r453 {n : ℕ} (h : TestFamily n) (st : State n [61,31,13,11,7,3] [61,13,11] 62) : False := by
  apply step h st 160 8 [3,11] [103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r454 h child
  · subst p
    exact r456 h child

theorem r452 {n : ℕ} (h : TestFamily n) (st : State n [127,43,31,13,11,7,3] [127,43,31,13] 128) : False := by
  apply step h st 250 8 [3,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
