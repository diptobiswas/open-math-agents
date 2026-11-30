import SparseTable17

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r43 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,63463,19423,7933,3967,607,223,31,19,7,5,3] [1048573,63463,19423,223] 1048574) : False := by
  apply step h st 7514654 23 [3,5,7,11,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r42 {n : ℕ} (h : TestFamily n) (st : State n [524287,63463,19423,7933,3967,607,223,31,19,7,5,3] [524287,63463,19423,223] 524288) : False := by
  apply step h st 4704856 23 [3,5,7,11] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r43 h child

theorem r41 {n : ℕ} (h : TestFamily n) (st : State n [155383,63463,19423,7933,3967,607,223,31,19,7,5,3] [155383,63463,223] 155384) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r40 {n : ℕ} (h : TestFamily n) (st : State n [131071,63463,19423,7933,3967,607,223,31,19,7,5,3] [131071,63463,19423,223] 131072) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r39 {n : ℕ} (h : TestFamily n) (st : State n [63463,19423,7933,3967,607,223,31,19,7,5,3] [63463,19423,223] 63464) : False := by
  apply step h st 2243206 22 [3,5,7,13] [131071,155383,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r40 h child
  · subst p
    exact r41 h child
  · subst p
    exact r42 h child

theorem r38 {n : ℕ} (h : TestFamily n) (st : State n [19423,7933,3967,607,223,31,19,7,5,3] [19423,7933,223] 19424) : False := by
  apply step h st 494683 19 [3,5,7,13,17] [63463,131071,155383]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r39 h child
  · subst p
    exact r44 h child
  · subst p
    exact r58 h child

theorem r37 {n : ℕ} (h : TestFamily n) (st : State n [8191,7933,3967,607,223,31,19,7,5,3] [8191,7933,607,223] 8192) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r36 {n : ℕ} (h : TestFamily n) (st : State n [7933,3967,607,223,31,19,7,5,3] [7933,607,223] 7934) : False := by
  apply step h st 139473 18 [3,5,7,17] [8191,19423,63463,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r37 h child
  · subst p
    exact r38 h child
  · subst p
    exact r60 h child
  · subst p
    exact r62 h child

theorem r35 {n : ℕ} (h : TestFamily n) (st : State n [3967,607,223,31,19,7,5,3] [3967,607,223] 3968) : False := by
  apply step h st 50571 16 [3,5,7,17] [7933,8191,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r36 h child
  · subst p
    exact r63 h child
  · subst p
    exact r344 h child

theorem r34 {n : ℕ} (h : TestFamily n) (st : State n [1783,607,223,31,19,7,5,3] [1783,607,31] 1784) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r33 {n : ℕ} (h : TestFamily n) (st : State n [1213,607,223,31,19,7,5,3] [1213,223,31] 1214) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r32 {n : ℕ} (h : TestFamily n) (st : State n [991,607,223,31,19,7,5,3] [991,607,223] 992) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r31 {n : ℕ} (h : TestFamily n) (st : State n [607,223,31,19,7,5,3] [607,223,31] 608) : False := by
  apply step h st 22233 15 [3,5,23,59] [991,1213,1783,3967,8191,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq | eq
  · subst p
    exact r32 h child
  · subst p
    exact r33 h child
  · subst p
    exact r34 h child
  · subst p
    exact r35 h child
  · subst p
    exact r345 h child
  · subst p
    exact r350 h child

theorem r30 {n : ℕ} (h : TestFamily n) (st : State n [223,31,19,7,5,3] [223,31,19] 224) : False := by
  apply step h st 4772 13 [3,5,7,11,13,23] [607,991,1783,3967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r31 h child
  · subst p
    exact r351 h child
  · subst p
    exact r361 h child
  · subst p
    exact r363 h child

theorem r29 {n : ℕ} (h : TestFamily n) (st : State n [151,31,19,7,5,3] [151,31,7] 152) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r28 {n : ℕ} (h : TestFamily n) (st : State n [127,31,19,7,5,3] [127,31,19,7] 128) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r27 {n : ℕ} (h : TestFamily n) (st : State n [61,31,19,7,5,3] [61,19,7] 62) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r26 {n : ℕ} (h : TestFamily n) (st : State n [37,31,19,7,5,3] [37,31,7] 38) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r25 {n : ℕ} (h : TestFamily n) (st : State n [31,19,7,5,3] [31,19,7] 32) : False := by
  apply step h st 1523 11 [3,5,7,11,13] [37,61,127,151,223,433,607,991,1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq | eq | eq | eq | eq
  · subst p
    exact r26 h child
  · subst p
    exact r27 h child
  · subst p
    exact r28 h child
  · subst p
    exact r29 h child
  · subst p
    exact r30 h child
  · subst p
    exact r364 h child
  · subst p
    exact r368 h child
  · subst p
    exact r372 h child
  · subst p
    exact r374 h child

theorem r24 {n : ℕ} (h : TestFamily n) (st : State n [19,7,5,3] [19,7] 20) : False := by
  apply step h st 210 8 [3,5] [31,37,127,151]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r25 h child
  · subst p
    exact r375 h child
  · subst p
    exact r381 h child
  · subst p
    exact r385 h child

theorem r23 {n : ℕ} (h : TestFamily n) (st : State n [1279,127,13,7,5,3] [1279,127,13] 1280) : False := by
  apply step h st 1455 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r22 {n : ℕ} (h : TestFamily n) (st : State n [1039,127,13,7,5,3] [1039,127] 1040) : False := by
  apply step h st 1195 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r21 {n : ℕ} (h : TestFamily n) (st : State n [127,13,7,5,3] [127,13,5] 128) : False := by
  apply step h st 1306 11 [3,5,7,11] [1039,1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r22 h child
  · subst p
    exact r23 h child

theorem r20 {n : ℕ} (h : TestFamily n) (st : State n [1279,103,13,7,5,3] [1279,103] 1280) : False := by
  apply step h st 1582 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
