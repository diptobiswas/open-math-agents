import SparseTable00

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r451 {n : ℕ} (h : TestFamily n) (st : State n [127,103,43,31,13,11,7,3] [127,103,43,31] 128) : False := by
  apply step h st 312 9 [3,5,11,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r450 {n : ℕ} (h : TestFamily n) (st : State n [103,43,31,13,11,7,3] [103,43,31] 104) : False := by
  apply step h st 216 8 [3,5] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r451 h child

theorem r449 {n : ℕ} (h : TestFamily n) (st : State n [127,61,43,31,13,11,7,3] [127,61,43,13] 128) : False := by
  apply step h st 376 9 [3,7,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r448 {n : ℕ} (h : TestFamily n) (st : State n [487,127,103,61,43,31,13,11,7,3] [487,127,103,43] 488) : False := by
  apply step h st 593 10 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r447 {n : ℕ} (h : TestFamily n) (st : State n [127,103,61,43,31,13,11,7,3] [127,103,61,43] 128) : False := by
  apply step h st 539 10 [3,5,7,11] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r448 h child

theorem r446 {n : ℕ} (h : TestFamily n) (st : State n [103,61,43,31,13,11,7,3] [103,61,43] 104) : False := by
  apply step h st 333 9 [3,5,11] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r447 h child

theorem r445 {n : ℕ} (h : TestFamily n) (st : State n [61,43,31,13,11,7,3] [61,43,13] 62) : False := by
  apply step h st 252 8 [3,5,11] [103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r446 h child
  · subst p
    exact r449 h child

theorem r444 {n : ℕ} (h : TestFamily n) (st : State n [43,31,13,11,7,3] [43,31,13] 44) : False := by
  apply step h st 179 8 [3,5] [61,103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r445 h child
  · subst p
    exact r450 h child
  · subst p
    exact r452 h child

theorem r443 {n : ℕ} (h : TestFamily n) (st : State n [31,13,11,7,3] [31,13,11] 32) : False := by
  apply step h st 127 7 [3] [43,61,103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r444 h child
  · subst p
    exact r453 h child
  · subst p
    exact r457 h child

theorem r442 {n : ℕ} (h : TestFamily n) (st : State n [13,11,7,3] [13,11] 14) : False := by
  apply step h st 73 7 [3,5] [31,43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r443 h child
  · subst p
    exact r459 h child

theorem r441 {n : ℕ} (h : TestFamily n) (st : State n [11,7,3] [11,7] 12) : False := by
  apply step h st 44 6 [3] [13,31,43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r442 h child
  · subst p
    exact r460 h child
  · subst p
    exact r464 h child

theorem r440 {n : ℕ} (h : TestFamily n) (st : State n [7,3] [7,3] 8) : False := by
  apply step h st 30 5 [3] [11,13,23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r441 h child
  · subst p
    exact r465 h child
  · subst p
    exact r472 h child

theorem r439 {n : ℕ} (h : TestFamily n) (st : State n [73,61,37,31,19,5,3] [73,61] 74) : False := by
  apply step h st 97 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r438 {n : ℕ} (h : TestFamily n) (st : State n [61,37,31,19,5,3] [61,37] 62) : False := by
  apply step h st 83 7 [3] [73]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r439 h child

theorem r437 {n : ℕ} (h : TestFamily n) (st : State n [37,31,19,5,3] [37,31] 38) : False := by
  apply step h st 72 7 [3] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r438 h child

theorem r436 {n : ℕ} (h : TestFamily n) (st : State n [31,19,5,3] [31,19] 32) : False := by
  apply step h st 58 6 [] [37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r437 h child

theorem r435 {n : ℕ} (h : TestFamily n) (st : State n [19,5,3] [19] 20) : False := by
  apply step h st 36 6 [] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r436 h child

theorem r434 {n : ℕ} (h : TestFamily n) (st : State n [79,7,5,3] [79,7] 80) : False := by
  apply step h st 105 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r433 {n : ℕ} (h : TestFamily n) (st : State n [139,31,7,5,3] [139,31] 140) : False := by
  apply step h st 159 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r432 {n : ℕ} (h : TestFamily n) (st : State n [223,127,31,7,5,3] [223,127,31,5] 224) : False := by
  apply step h st 264 9 [3,11,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r431 {n : ℕ} (h : TestFamily n) (st : State n [139,127,31,7,5,3] [139,127,31] 140) : False := by
  apply step h st 234 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r430 {n : ℕ} (h : TestFamily n) (st : State n [127,31,7,5,3] [127,31,7,5] 128) : False := by
  apply step h st 241 8 [3] [139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r431 h child
  · subst p
    exact r432 h child

theorem r429 {n : ℕ} (h : TestFamily n) (st : State n [223,157,79,31,7,5,3] [223,157,31] 224) : False := by
  apply step h st 291 9 [3,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r428 {n : ℕ} (h : TestFamily n) (st : State n [157,79,31,7,5,3] [157,31,7] 158) : False := by
  apply step h st 258 9 [3,13] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r429 h child

end UnitaryResearch.SparseTable
