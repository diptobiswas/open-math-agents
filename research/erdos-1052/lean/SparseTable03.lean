import SparseTable02

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r403 {n : ℕ} (h : TestFamily n) (st : State n [487,223,127,79,61,31,7,5,3] [487,223,127,79] 488) : False := by
  apply step h st 820 10 [3,7] [631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r404 h child

theorem r402 {n : ℕ} (h : TestFamily n) (st : State n [223,127,79,61,31,7,5,3] [223,127,79,61] 224) : False := by
  apply step h st 719 10 [3,5,7,11] [487,631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r403 h child
  · subst p
    exact r405 h child

theorem r401 {n : ℕ} (h : TestFamily n) (st : State n [487,157,127,79,61,31,7,5,3] [487,157,127,7] 488) : False := by
  apply step h st 940 10 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r400 {n : ℕ} (h : TestFamily n) (st : State n [853,313,157,127,79,61,31,7,5,3] [853,313,127] 854) : False := by
  apply step h st 956 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r399 {n : ℕ} (h : TestFamily n) (st : State n [487,313,157,127,79,61,31,7,5,3] [487,313,127,7] 488) : False := by
  apply step h st 1252 11 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r398 {n : ℕ} (h : TestFamily n) (st : State n [313,157,127,79,61,31,7,5,3] [313,127,61,7] 314) : False := by
  apply step h st 1032 11 [3,5,7] [487,853]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r399 h child
  · subst p
    exact r400 h child

theorem r397 {n : ℕ} (h : TestFamily n) (st : State n [487,223,157,127,79,61,31,7,5,3] [487,223,157,127] 488) : False := by
  apply step h st 1446 11 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r396 {n : ℕ} (h : TestFamily n) (st : State n [2503,1783,487,313,223,157,127,79,61,31,7,5,3] [2503,1783,487,127] 2504) : False := by
  apply step h st 2888 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r395 {n : ℕ} (h : TestFamily n) (st : State n [1783,487,313,223,157,127,79,61,31,7,5,3] [1783,487,313,127] 1784) : False := by
  apply step h st 2635 12 [3,23] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r396 h child

theorem r394 {n : ℕ} (h : TestFamily n) (st : State n [487,313,223,157,127,79,61,31,7,5,3] [487,313,223,127] 488) : False := by
  apply step h st 2346 12 [3,5,7,23] [1783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r395 h child

theorem r393 {n : ℕ} (h : TestFamily n) (st : State n [313,223,157,127,79,61,31,7,5,3] [313,223,127,61] 314) : False := by
  apply step h st 1675 11 [3,5,7] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r394 h child

theorem r392 {n : ℕ} (h : TestFamily n) (st : State n [223,157,127,79,61,31,7,5,3] [223,157,127,61] 224) : False := by
  apply step h st 1159 11 [3,5,7,11] [313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r393 h child
  · subst p
    exact r397 h child

theorem r391 {n : ℕ} (h : TestFamily n) (st : State n [157,127,79,61,31,7,5,3] [157,127,61,7] 158) : False := by
  apply step h st 810 10 [3,7,11] [223,313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r392 h child
  · subst p
    exact r398 h child
  · subst p
    exact r401 h child

theorem r390 {n : ℕ} (h : TestFamily n) (st : State n [127,79,61,31,7,5,3] [127,79,61,7] 128) : False := by
  apply step h st 567 10 [3,7,11] [157,223,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r391 h child
  · subst p
    exact r402 h child
  · subst p
    exact r406 h child

theorem r389 {n : ℕ} (h : TestFamily n) (st : State n [79,61,31,7,5,3] [79,61,7] 80) : False := by
  apply step h st 345 9 [3,11] [127,157,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r390 h child
  · subst p
    exact r407 h child
  · subst p
    exact r414 h child

theorem r388 {n : ℕ} (h : TestFamily n) (st : State n [61,31,7,5,3] [61,7,5] 62) : False := by
  apply step h st 241 8 [3,11] [79,127,139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r389 h child
  · subst p
    exact r415 h child
  · subst p
    exact r419 h child
  · subst p
    exact r420 h child

theorem r387 {n : ℕ} (h : TestFamily n) (st : State n [31,7,5,3] [31,7,5] 32) : False := by
  apply step h st 174 8 [3,5] [61,79,127,139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r388 h child
  · subst p
    exact r421 h child
  · subst p
    exact r430 h child
  · subst p
    exact r433 h child

theorem r386 {n : ℕ} (h : TestFamily n) (st : State n [223,151,19,7,5,3] [223,151] 224) : False := by
  apply step h st 295 9 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r385 {n : ℕ} (h : TestFamily n) (st : State n [151,19,7,5,3] [151,7] 152) : False := by
  apply step h st 253 8 [] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r386 h child

theorem r384 {n : ℕ} (h : TestFamily n) (st : State n [223,127,19,7,5,3] [223,127,19] 224) : False := by
  apply step h st 385 9 [3,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r383 {n : ℕ} (h : TestFamily n) (st : State n [223,151,127,19,7,5,3] [223,151,127] 224) : False := by
  apply step h st 516 10 [3,5,7,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r382 {n : ℕ} (h : TestFamily n) (st : State n [151,127,19,7,5,3] [151,127,7] 152) : False := by
  apply step h st 420 9 [3,7,11] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r383 h child

theorem r381 {n : ℕ} (h : TestFamily n) (st : State n [127,19,7,5,3] [127,19,7] 128) : False := by
  apply step h st 329 9 [3,5,11] [151,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r382 h child
  · subst p
    exact r384 h child

theorem r380 {n : ℕ} (h : TestFamily n) (st : State n [223,37,19,7,5,3] [223,37] 224) : False := by
  apply step h st 1116 11 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
