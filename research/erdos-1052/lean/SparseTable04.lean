import SparseTable03

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r379 {n : ℕ} (h : TestFamily n) (st : State n [1777,127,37,19,7,5,3] [1777,37] 1778) : False := by
  apply step h st 2466 12 [3,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r378 {n : ℕ} (h : TestFamily n) (st : State n [223,127,37,19,7,5,3] [223,127,37] 224) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r377 {n : ℕ} (h : TestFamily n) (st : State n [127,37,19,7,5,3] [127,37,7] 128) : False := by
  apply step h st 2627 12 [3,5,7,11,19,23] [223,1777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r378 h child
  · subst p
    exact r379 h child

theorem r376 {n : ℕ} (h : TestFamily n) (st : State n [73,37,19,7,5,3] [73,7] 74) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r375 {n : ℕ} (h : TestFamily n) (st : State n [37,19,7,5,3] [37,7] 38) : False := by
  apply step h st 688 10 [3,5,7,11] [73,127,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r376 h child
  · subst p
    exact r377 h child
  · subst p
    exact r380 h child

theorem r374 {n : ℕ} (h : TestFamily n) (st : State n [1063,31,19,7,5,3] [1063,31] 1064) : False := by
  apply step h st 1422 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r373 {n : ℕ} (h : TestFamily n) (st : State n [1063,991,31,19,7,5,3] [1063,991] 1064) : False := by
  apply step h st 1732 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r372 {n : ℕ} (h : TestFamily n) (st : State n [991,31,19,7,5,3] [991,19,7] 992) : False := by
  apply step h st 1799 11 [3] [1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r373 h child

theorem r371 {n : ℕ} (h : TestFamily n) (st : State n [1213,607,31,19,7,5,3] [1213,31,7] 1214) : False := by
  apply step h st 2440 12 [3,5,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r370 {n : ℕ} (h : TestFamily n) (st : State n [1213,991,607,31,19,7,5,3] [1213,991,7] 1214) : False := by
  apply step h st 3236 12 [3,5,7,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r369 {n : ℕ} (h : TestFamily n) (st : State n [991,607,31,19,7,5,3] [991,607,7] 992) : False := by
  apply step h st 2555 12 [3,7,23] [1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r370 h child

theorem r368 {n : ℕ} (h : TestFamily n) (st : State n [607,31,19,7,5,3] [607,31,7] 608) : False := by
  apply step h st 2032 11 [3,5] [991,1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r369 h child
  · subst p
    exact r371 h child

theorem r367 {n : ℕ} (h : TestFamily n) (st : State n [3463,1213,607,433,31,19,7,5,3] [3463,1213] 3464) : False := by
  apply step h st 5318 13 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r366 {n : ℕ} (h : TestFamily n) (st : State n [1213,607,433,31,19,7,5,3] [1213,433] 1214) : False := by
  apply step h st 4462 13 [3,5,23] [3463]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r367 h child

theorem r365 {n : ℕ} (h : TestFamily n) (st : State n [607,433,31,19,7,5,3] [607,433] 608) : False := by
  apply step h st 3058 12 [3,5,23] [1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r366 h child

theorem r364 {n : ℕ} (h : TestFamily n) (st : State n [433,31,19,7,5,3] [433,19] 434) : False := by
  apply step h st 1877 11 [3,5,7] [607]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r365 h child

theorem r363 {n : ℕ} (h : TestFamily n) (st : State n [3967,223,31,19,7,5,3] [3967,223,19] 3968) : False := by
  apply step h st 5424 13 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r362 {n : ℕ} (h : TestFamily n) (st : State n [3967,1783,223,31,19,7,5,3] [3967,1783,19] 3968) : False := by
  apply step h st 7794 13 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r361 {n : ℕ} (h : TestFamily n) (st : State n [1783,223,31,19,7,5,3] [1783,31,19] 1784) : False := by
  apply step h st 6515 13 [3,5,7,11,23] [3967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r362 h child

theorem r360 {n : ℕ} (h : TestFamily n) (st : State n [8191,991,223,31,19,7,5,3] [8191,991,223,19] 8192) : False := by
  apply step h st 12433 14 [37,71] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r359 {n : ℕ} (h : TestFamily n) (st : State n [8191,7927,991,223,31,19,7,5,3] [8191,7927,223,19] 8192) : False := by
  apply step h st 14302 14 [3,37,71] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r358 {n : ℕ} (h : TestFamily n) (st : State n [7927,991,223,31,19,7,5,3] [7927,223,19] 7928) : False := by
  apply step h st 10405 14 [37,71] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r359 h child

theorem r357 {n : ℕ} (h : TestFamily n) (st : State n [16381,8191,1783,991,223,31,19,7,5,3] [16381,1783,991,19] 16382) : False := by
  apply step h st 34936 16 [3,7,19,181] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r356 {n : ℕ} (h : TestFamily n) (st : State n [8191,1783,991,223,31,19,7,5,3] [8191,1783,991,19] 8192) : False := by
  apply step h st 29664 15 [3,17,71] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r357 h child

end UnitaryResearch.SparseTable
