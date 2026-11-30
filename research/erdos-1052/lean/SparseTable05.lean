import SparseTable04

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r355 {n : ℕ} (h : TestFamily n) (st : State n [16381,8191,7927,1783,991,223,31,19,7,5,3] [16381,7927,1783,19] 16382) : False := by
  apply step h st 55211 16 [3,7,167,181] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r354 {n : ℕ} (h : TestFamily n) (st : State n [8191,7927,1783,991,223,31,19,7,5,3] [8191,7927,1783,19] 8192) : False := by
  apply step h st 43105 16 [3,7,17,71,83,167] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r355 h child

theorem r353 {n : ℕ} (h : TestFamily n) (st : State n [7927,1783,991,223,31,19,7,5,3] [7927,1783,19] 7928) : False := by
  apply step h st 24971 15 [3,17,71,83] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r354 h child

theorem r352 {n : ℕ} (h : TestFamily n) (st : State n [1783,991,223,31,19,7,5,3] [1783,991,19] 1784) : False := by
  apply step h st 18990 15 [3,5,7,11,17,23,71] [7927,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r353 h child
  · subst p
    exact r356 h child

theorem r351 {n : ℕ} (h : TestFamily n) (st : State n [991,223,31,19,7,5,3] [991,223,19] 992) : False := by
  apply step h st 9198 14 [3,5,7,11,23,37] [1783,7927,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r352 h child
  · subst p
    exact r358 h child
  · subst p
    exact r360 h child

theorem r350 {n : ℕ} (h : TestFamily n) (st : State n [19423,607,223,31,19,7,5,3] [19423,223,31] 19424) : False := by
  apply step h st 25107 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r349 {n : ℕ} (h : TestFamily n) (st : State n [19423,8191,607,223,31,19,7,5,3] [19423,8191,223,31] 19424) : False := by
  apply step h st 43442 16 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r348 {n : ℕ} (h : TestFamily n) (st : State n [37633,16381,8191,607,223,31,19,7,5,3] [37633,16381,223] 37634) : False := by
  apply step h st 41650 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r347 {n : ℕ} (h : TestFamily n) (st : State n [19423,16381,8191,607,223,31,19,7,5,3] [19423,16381,223,31] 19424) : False := by
  apply step h st 55766 16 [3,5,7,17,29,181] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r346 {n : ℕ} (h : TestFamily n) (st : State n [16381,8191,607,223,31,19,7,5,3] [16381,607,223,31] 16382) : False := by
  apply step h st 45000 16 [3,7,17,181] [19423,37633]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r347 h child
  · subst p
    exact r348 h child

theorem r345 {n : ℕ} (h : TestFamily n) (st : State n [8191,607,223,31,19,7,5,3] [8191,607,223,31] 8192) : False := by
  apply step h st 36618 16 [3,5,7,17,59] [16381,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r346 h child
  · subst p
    exact r349 h child

theorem r344 {n : ℕ} (h : TestFamily n) (st : State n [19423,3967,607,223,31,19,7,5,3] [19423,3967,223] 19424) : False := by
  apply step h st 68371 17 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r343 {n : ℕ} (h : TestFamily n) (st : State n [131071,8191,3967,607,223,31,19,7,5,3] [131071,8191,3967,607,223] 131072) : False := by
  apply step h st 205763 18 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r342 {n : ℕ} (h : TestFamily n) (st : State n [131071,126943,8191,3967,607,223,31,19,7,5,3] [131071,126943,8191,607,223] 131072) : False := by
  apply step h st 232705 18 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r341 {n : ℕ} (h : TestFamily n) (st : State n [126943,8191,3967,607,223,31,19,7,5,3] [126943,8191,607,223] 126944) : False := by
  apply step h st 177014 18 [3] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r342 h child

theorem r340 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,19423,3967,223] 524288) : False := by
  apply step h st 758295 20 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r339 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,19423,3967,223] 524288) : False := by
  apply step h st 845672 20 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r338 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,19423,8191,3967,607,223,31,19,7,5,3] [524221,19423,3967,223] 524222) : False := by
  apply step h st 649976 20 [5] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r339 h child

theorem r337 {n : ℕ} (h : TestFamily n) (st : State n [262111,19423,8191,3967,607,223,31,19,7,5,3] [262111,19423,3967,223] 262112) : False := by
  apply step h st 589107 20 [3,5,13] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r338 h child
  · subst p
    exact r340 h child

theorem r336 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,8191,3967,223] 524288) : False := by
  apply step h st 883730 20 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r335 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,3967,223] 1048574) : False := by
  apply step h st 1264324 21 [3,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r334 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,3967,223] 524288) : False := by
  apply step h st 1164068 21 [3] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r335 h child

theorem r333 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,3967,223] 1048574) : False := by
  apply step h st 1527463 21 [3,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r332 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,3967,223] 524288) : False := by
  apply step h st 1383509 21 [3,17,89] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r333 h child

end UnitaryResearch.SparseTable
