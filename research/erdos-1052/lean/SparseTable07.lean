import SparseTable06

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r307 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,155383,131071,3967,223] 2096894) : False := by
  apply step h st 2745285 22 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r306 {n : ℕ} (h : TestFamily n) (st : State n [2096893,2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,2031103,1048573,155383,131071,223] 2096894) : False := by
  apply step h st 2998595 22 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r305 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,1048447,155383,131071,223] 2031104) : False := by
  apply step h st 2752580 22 [3,5,7] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r306 h child

theorem r304 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1769281,1048573,155383,131071] 2096894) : False := by
  apply step h st 2660093 22 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r303 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,1048447,155383,131071] 1769282) : False := by
  apply step h st 2439080 22 [3,5,7] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r304 h child

theorem r302 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,155383,131071,3967,223] 1048574) : False := by
  apply step h st 2537640 22 [3,5,7,89] [1769281,2031103,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r303 h child
  · subst p
    exact r305 h child
  · subst p
    exact r307 h child

theorem r301 {n : ℕ} (h : TestFamily n) (st : State n [1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,131071,3967,223] 1048448) : False := by
  apply step h st 2204237 22 [3,5,7,13,89] [1048573,1769281,2031103,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r302 h child
  · subst p
    exact r308 h child
  · subst p
    exact r309 h child
  · subst p
    exact r311 h child

theorem r300 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,131071,8191,3967,223] 524288) : False := by
  apply step h st 1948241 21 [3,5,13,89] [1048447,1048573,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r301 h child
  · subst p
    exact r312 h child
  · subst p
    exact r315 h child

theorem r299 {n : ℕ} (h : TestFamily n) (st : State n [2031103,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,262111,155383,131071,223] 2031104) : False := by
  apply step h st 2408654 22 [3,7,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r298 {n : ℕ} (h : TestFamily n) (st : State n [1769281,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,262111,155383,131071] 1769282) : False := by
  apply step h st 2090768 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r297 {n : ℕ} (h : TestFamily n) (st : State n [2031103,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524287,262111,155383,131071,223] 2031104) : False := by
  apply step h st 4097283 22 [3,5,7,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r296 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,262111,155383,131071] 1769282) : False := by
  apply step h st 3653284 22 [3,7,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r295 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,262111,155383,3967,223] 4194272) : False := by
  apply step h st 4991775 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r294 {n : ℕ} (h : TestFamily n) (st : State n [4194271,2031103,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,262111,155383,223] 4194272) : False := by
  apply step h st 5897683 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r293 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,262111,155383,131071,223] 2031104) : False := by
  apply step h st 5421247 23 [3,5,7,13] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r294 h child

theorem r292 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1769281,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,1048573,262111,155383] 4194272) : False := by
  apply step h st 5302886 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r291 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,262111,155383,131071] 1769282) : False := by
  apply step h st 4863657 23 [3,5,7,13] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r292 h child

theorem r290 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,131071,3967,223] 1048574) : False := by
  apply step h st 4646175 23 [3,5,7,13,89] [1769281,2031103,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r291 h child
  · subst p
    exact r293 h child
  · subst p
    exact r295 h child

theorem r289 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,131071,3967,223] 524288) : False := by
  apply step h st 3638539 22 [3,5,7,13,89] [1048573,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r290 h child
  · subst p
    exact r296 h child
  · subst p
    exact r297 h child

theorem r288 {n : ℕ} (h : TestFamily n) (st : State n [2031103,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524221,155383,131071,223] 2031104) : False := by
  apply step h st 3585344 22 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r287 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524221,155383,131071] 1769282) : False := by
  apply step h st 3131583 22 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r286 {n : ℕ} (h : TestFamily n) (st : State n [7077127,4194271,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,4194271,524287,524221,155383] 7077128) : False := by
  apply step h st 7077128 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r285 {n : ℕ} (h : TestFamily n) (st : State n [4194271,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,524221,155383,3967,223] 4194272) : False := by
  apply step h st 7106818 23 [3,5] [7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r286 h child

theorem r284 {n : ℕ} (h : TestFamily n) (st : State n [4194271,2031103,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,524287,524221,155383,223] 4194272) : False := by
  apply step h st 9095994 24 [3,5,7,17,47] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
