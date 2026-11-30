import SparseTable01

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r427 {n : ℕ} (h : TestFamily n) (st : State n [223,127,79,31,7,5,3] [223,127,79,31] 224) : False := by
  apply step h st 365 9 [3,11,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r426 {n : ℕ} (h : TestFamily n) (st : State n [313,157,127,79,31,7,5,3] [313,127,31,7] 314) : False := by
  apply step h st 431 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r425 {n : ℕ} (h : TestFamily n) (st : State n [313,223,157,127,79,31,7,5,3] [313,223,127,31] 314) : False := by
  apply step h st 513 10 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r424 {n : ℕ} (h : TestFamily n) (st : State n [223,157,127,79,31,7,5,3] [223,157,127,31] 224) : False := by
  apply step h st 452 9 [3,5,11,13] [313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r425 h child

theorem r423 {n : ℕ} (h : TestFamily n) (st : State n [157,127,79,31,7,5,3] [157,127,31,7] 158) : False := by
  apply step h st 387 9 [3,11,13] [223,313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r424 h child
  · subst p
    exact r426 h child

theorem r422 {n : ℕ} (h : TestFamily n) (st : State n [127,79,31,7,5,3] [127,79,31,7] 128) : False := by
  apply step h st 321 9 [3,11,13] [157,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r423 h child
  · subst p
    exact r427 h child

theorem r421 {n : ℕ} (h : TestFamily n) (st : State n [79,31,7,5,3] [79,31,7] 80) : False := by
  apply step h st 222 8 [3] [127,157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r422 h child
  · subst p
    exact r428 h child

theorem r420 {n : ℕ} (h : TestFamily n) (st : State n [223,61,31,7,5,3] [223,61,5] 224) : False := by
  apply step h st 270 9 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r419 {n : ℕ} (h : TestFamily n) (st : State n [139,61,31,7,5,3] [139,61] 140) : False := by
  apply step h st 233 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r418 {n : ℕ} (h : TestFamily n) (st : State n [223,127,61,31,7,5,3] [223,127,61,5] 224) : False := by
  apply step h st 411 9 [3,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r417 {n : ℕ} (h : TestFamily n) (st : State n [277,139,127,61,31,7,5,3] [277,127,61] 278) : False := by
  apply step h st 436 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r416 {n : ℕ} (h : TestFamily n) (st : State n [139,127,61,31,7,5,3] [139,127,61] 140) : False := by
  apply step h st 377 9 [3,11] [277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r417 h child

theorem r415 {n : ℕ} (h : TestFamily n) (st : State n [127,61,31,7,5,3] [127,61,7,5] 128) : False := by
  apply step h st 356 9 [3,11] [139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r416 h child
  · subst p
    exact r418 h child

theorem r414 {n : ℕ} (h : TestFamily n) (st : State n [223,79,61,31,7,5,3] [223,79,61] 224) : False := by
  apply step h st 408 9 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r413 {n : ℕ} (h : TestFamily n) (st : State n [487,313,157,79,61,31,7,5,3] [487,313,7] 488) : False := by
  apply step h st 574 10 [7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r412 {n : ℕ} (h : TestFamily n) (st : State n [313,157,79,61,31,7,5,3] [313,61,7] 314) : False := by
  apply step h st 514 10 [3,7] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r413 h child

theorem r411 {n : ℕ} (h : TestFamily n) (st : State n [487,223,157,79,61,31,7,5,3] [487,223,157] 488) : False := by
  apply step h st 620 10 [7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r410 {n : ℕ} (h : TestFamily n) (st : State n [487,313,223,157,79,61,31,7,5,3] [487,313,223] 488) : False := by
  apply step h st 773 10 [5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r409 {n : ℕ} (h : TestFamily n) (st : State n [313,223,157,79,61,31,7,5,3] [313,223,61] 314) : False := by
  apply step h st 667 10 [5,7] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r410 h child

theorem r408 {n : ℕ} (h : TestFamily n) (st : State n [223,157,79,61,31,7,5,3] [223,157,61] 224) : False := by
  apply step h st 550 10 [3,5,7] [313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r409 h child
  · subst p
    exact r411 h child

theorem r407 {n : ℕ} (h : TestFamily n) (st : State n [157,79,61,31,7,5,3] [157,61,7] 158) : False := by
  apply step h st 442 9 [3] [223,313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r408 h child
  · subst p
    exact r412 h child

theorem r406 {n : ℕ} (h : TestFamily n) (st : State n [487,127,79,61,31,7,5,3] [487,127,79,7] 488) : False := by
  apply step h st 628 10 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r405 {n : ℕ} (h : TestFamily n) (st : State n [631,223,127,79,61,31,7,5,3] [631,223,127,61] 632) : False := by
  apply step h st 794 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r404 {n : ℕ} (h : TestFamily n) (st : State n [631,487,223,127,79,61,31,7,5,3] [631,487,223,127] 632) : False := by
  apply step h st 919 10 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
