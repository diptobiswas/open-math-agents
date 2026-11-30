import SparseTable07

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r283 {n : ℕ} (h : TestFamily n) (st : State n [2031103,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524287,524221,155383,131071,223] 2031104) : False := by
  apply step h st 8010267 23 [3,5,7,17,41] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r284 h child

theorem r282 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1769281,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,524287,524221,155383] 4194272) : False := by
  apply step h st 8302899 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r281 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,524221,155383,131071] 1769282) : False := by
  apply step h st 7274320 23 [3,5,7,13,41] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r282 h child

theorem r280 {n : ℕ} (h : TestFamily n) (st : State n [7077127,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,1048573,524221,155383,131071] 7077128) : False := by
  apply step h st 10037261 24 [3,7,47] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r279 {n : ℕ} (h : TestFamily n) (st : State n [7077127,4194271,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,4194271,1048573,524221,155383] 7077128) : False := by
  apply step h st 12106721 24 [3,7,47] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r278 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,524221,155383,3967,223] 4194272) : False := by
  apply step h st 12329670 24 [3,5,7,17,47] [7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r279 h child

theorem r277 {n : ℕ} (h : TestFamily n) (st : State n [16248823,4194271,2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [16248823,4194271,1048573,524221,155383,223] 16248824) : False := by
  apply step h st 21511255 25 [3,7,1447] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r276 {n : ℕ} (h : TestFamily n) (st : State n [4194271,2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,524221,155383,223] 4194272) : False := by
  apply step h st 19867395 25 [3,5,7,17,47,1447] [16248823]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r277 h child

theorem r275 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,524221,155383,131071,223] 2031104) : False := by
  apply step h st 15329195 24 [3,5,7,17,41,47] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r276 h child

theorem r274 {n : ℕ} (h : TestFamily n) (st : State n [14154247,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [14154247,1048573,524221,155383,131071] 14154248) : False := by
  apply step h st 15551204 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r273 {n : ℕ} (h : TestFamily n) (st : State n [14154247,4194271,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [14154247,4194271,1048573,524221,155383] 14154248) : False := by
  apply step h st 21153422 25 [3,7,1447] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r272 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,1048573,524221,155383] 4194272) : False := by
  apply step h st 19113108 25 [3,5,7,47,1447] [14154247]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r273 h child

theorem r271 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,524221,155383,131071] 1769282) : False := by
  apply step h st 14419581 24 [3,5,7,13,41,47] [4194271,14154247]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r272 h child
  · subst p
    exact r274 h child

theorem r270 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,131071,3967,223] 1048574) : False := by
  apply step h st 10415967 24 [3,5,7,17,41,47,89] [1769281,2031103,4194271,7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r271 h child
  · subst p
    exact r275 h child
  · subst p
    exact r278 h child
  · subst p
    exact r280 h child

theorem r269 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,131071,3967,223] 524288) : False := by
  apply step h st 6426272 23 [3,5,7,13,17,41,89] [1048573,1769281,2031103,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r270 h child
  · subst p
    exact r281 h child
  · subst p
    exact r283 h child
  · subst p
    exact r285 h child

theorem r268 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,131071,3967,223] 524222) : False := by
  apply step h st 3183896 22 [3,5,7,13,17,89] [524287,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r269 h child
  · subst p
    exact r287 h child
  · subst p
    exact r288 h child

theorem r267 {n : ℕ} (h : TestFamily n) (st : State n [262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,131071,3967,223] 262112) : False := by
  apply step h st 2220559 22 [3,5,7,11,13,89] [524221,524287,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r268 h child
  · subst p
    exact r289 h child
  · subst p
    exact r298 h child
  · subst p
    exact r299 h child

theorem r266 {n : ℕ} (h : TestFamily n) (st : State n [155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [155383,131071,8191,3967,223] 155384) : False := by
  apply step h st 1383415 21 [3,5,11,13,89] [262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r267 h child
  · subst p
    exact r300 h child
  · subst p
    exact r316 h child

theorem r265 {n : ℕ} (h : TestFamily n) (st : State n [131071,19423,8191,3967,607,223,31,19,7,5,3] [131071,19423,8191,3967,223] 131072) : False := by
  apply step h st 845637 20 [3,5,11,13] [155383,262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r266 h child
  · subst p
    exact r317 h child
  · subst p
    exact r325 h child

theorem r264 {n : ℕ} (h : TestFamily n) (st : State n [524287,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,126943,19423,8191,223] 524288) : False := by
  apply step h st 972214 20 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r263 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,126943,19423,223] 1048574) : False := by
  apply step h st 1453597 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r262 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,126943,19423,223] 524288) : False := by
  apply step h st 1322632 21 [3,5,211] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r263 h child

theorem r261 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,126943,19423,223] 1048574) : False := by
  apply step h st 1812604 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r260 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,126943,19423,223] 524288) : False := by
  apply step h st 1613392 21 [3,5,17,211] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r261 h child

end UnitaryResearch.SparseTable
