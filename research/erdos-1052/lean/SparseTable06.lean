import SparseTable05

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r331 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,3967,223] 524222) : False := by
  apply step h st 997793 20 [3] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r332 h child

theorem r330 {n : ℕ} (h : TestFamily n) (st : State n [262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,3967,223] 262112) : False := by
  apply step h st 861195 20 [3,5,13] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r331 h child
  · subst p
    exact r334 h child

theorem r329 {n : ℕ} (h : TestFamily n) (st : State n [155383,19423,8191,3967,607,223,31,19,7,5,3] [155383,8191,3967,223] 155384) : False := by
  apply step h st 676083 20 [3,5,13] [262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r330 h child
  · subst p
    exact r336 h child

theorem r328 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,131071,19423,8191,3967,223] 1048574) : False := by
  apply step h st 1168348 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r327 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1048447,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,131071,19423,3967,223] 1048574) : False := by
  apply step h st 1255813 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r326 {n : ℕ} (h : TestFamily n) (st : State n [1048447,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,131071,19423,3967,223] 1048448) : False := by
  apply step h st 1168358 21 [3,13] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r327 h child

theorem r325 {n : ℕ} (h : TestFamily n) (st : State n [524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,131071,19423,8191,3967,223] 524288) : False := by
  apply step h st 1092283 21 [3,5,13] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r326 h child
  · subst p
    exact r328 h child

theorem r324 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,131071,19423,3967,223] 1048574) : False := by
  apply step h st 1619535 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r323 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,131071,19423,3967,223] 524288) : False := by
  apply step h st 1476961 21 [3,5,13] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r324 h child

theorem r322 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,524221,131071,19423] 1769282) : False := by
  apply step h st 1769282 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r321 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,524221,131071,19423] 1769282) : False := by
  apply step h st 1890209 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r320 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,131071,19423,3967,223] 1048574) : False := by
  apply step h st 2007077 21 [3,5] [1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r321 h child

theorem r319 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,131071,19423,3967,223] 524288) : False := by
  apply step h st 1792624 21 [3,5,13,17] [1048573,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r320 h child
  · subst p
    exact r322 h child

theorem r318 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524221,131071,19423,3967,223] 524222) : False := by
  apply step h st 1292370 21 [3,5,13,17] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r319 h child

theorem r317 {n : ℕ} (h : TestFamily n) (st : State n [262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [262111,131071,19423,3967,223] 262112) : False := by
  apply step h st 1098866 21 [3,5,11,13] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r318 h child
  · subst p
    exact r323 h child

theorem r316 {n : ℕ} (h : TestFamily n) (st : State n [1048447,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,131071,3967,223] 1048448) : False := by
  apply step h st 1527368 21 [3,13,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r315 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,155383,131071,8191] 1769282) : False := by
  apply step h st 1830703 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r314 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,155383,131071,8191,223] 2031104) : False := by
  apply step h st 2364584 22 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r313 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,155383,131071,8191] 1769282) : False := by
  apply step h st 2091531 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r312 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,131071,8191,3967,223] 1048574) : False := by
  apply step h st 2204202 22 [3,5,7,89] [1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r313 h child
  · subst p
    exact r314 h child

theorem r311 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,524287,155383,131071,3967,223] 2096894) : False := by
  apply step h st 2359238 22 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r310 {n : ℕ} (h : TestFamily n) (st : State n [2096893,2031103,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,2031103,524287,155383,131071,223] 2096894) : False := by
  apply step h st 2543919 22 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r309 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048447,524287,155383,131071,223] 2031104) : False := by
  apply step h st 2364624 22 [3,7] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r310 h child

theorem r308 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048447,524287,155383,131071] 1769282) : False := by
  apply step h st 2091567 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
