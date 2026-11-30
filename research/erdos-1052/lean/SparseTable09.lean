import SparseTable08

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r259 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,126943,19423,223] 524222) : False := by
  apply step h st 1133710 21 [3,5,17,211] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r260 h child

theorem r258 {n : ℕ} (h : TestFamily n) (st : State n [262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,126943,19423,223] 262112) : False := by
  apply step h st 960591 20 [3,5,13] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r259 h child
  · subst p
    exact r262 h child

theorem r257 {n : ℕ} (h : TestFamily n) (st : State n [1048447,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,126943,223] 1048448) : False := by
  apply step h st 1345594 21 [3,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r256 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,126943,8191,223] 1048574) : False := by
  apply step h st 1996929 21 [3,5,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r255 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,155383,126943,223] 2096894) : False := by
  apply step h st 2508925 22 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r254 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,155383,126943,223] 1048574) : False := by
  apply step h st 2311385 22 [3,5,7,89] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r255 h child

theorem r253 {n : ℕ} (h : TestFamily n) (st : State n [1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,126943,223] 1048448) : False := by
  apply step h st 1996962 21 [3,5,89] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r254 h child

theorem r252 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,126943,8191,223] 524288) : False := by
  apply step h st 1757813 21 [3,89,211] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r253 h child
  · subst p
    exact r256 h child

theorem r251 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,126943,223] 1048574) : False := by
  apply step h st 4381029 23 [3,5,7,13,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r250 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,126943,223] 524288) : False := by
  apply step h st 3374085 22 [3,5,7,13,89,211] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r251 h child

theorem r249 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,126943,223] 1048574) : False := by
  apply step h st 10869511 24 [3,5,7,17,41,47,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r248 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,126943,223] 524288) : False := by
  apply step h st 6245308 23 [3,5,7,17,41,89,211] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r249 h child

theorem r247 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,126943,223] 524222) : False := by
  apply step h st 2892241 22 [3,5,7,17,89,211] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r248 h child

theorem r246 {n : ℕ} (h : TestFamily n) (st : State n [262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,126943,223] 262112) : False := by
  apply step h st 1981303 21 [3,5,13,89,211] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r247 h child
  · subst p
    exact r250 h child

theorem r245 {n : ℕ} (h : TestFamily n) (st : State n [155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [155383,126943,8191,223] 155384) : False := by
  apply step h st 1215585 21 [3,5,13,211] [262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r246 h child
  · subst p
    exact r252 h child
  · subst p
    exact r257 h child

theorem r244 {n : ℕ} (h : TestFamily n) (st : State n [1048447,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,131071,126943,19423,223] 1048448) : False := by
  apply step h st 1812470 21 [3,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r243 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,131071,126943,19423,8191,223] 1048574) : False := by
  apply step h st 2750544 22 [3,5,7,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r242 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,524287,131071,126943,19423,223] 2096894) : False := by
  apply step h st 2996243 22 [3,7,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r241 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,131071,126943,19423,223] 2096894) : False := by
  apply step h st 3647683 22 [3,5,7,11] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r240 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,131071,126943,19423,223] 1048574) : False := by
  apply step h st 3289987 22 [3,5,7,11] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r241 h child

theorem r239 {n : ℕ} (h : TestFamily n) (st : State n [1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,131071,126943,19423,223] 1048448) : False := by
  apply step h st 2750598 22 [3,5,7,11,13] [1048573,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r240 h child
  · subst p
    exact r242 h child

theorem r238 {n : ℕ} (h : TestFamily n) (st : State n [524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,131071,126943,19423,8191,223] 524288) : False := by
  apply step h st 2363121 22 [3,5,7,13,211] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r239 h child
  · subst p
    exact r243 h child

theorem r237 {n : ℕ} (h : TestFamily n) (st : State n [4194271,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,262111,126943,19423,223] 4194272) : False := by
  apply step h st 5888590 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r236 {n : ℕ} (h : TestFamily n) (st : State n [8662657,4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,1048573,262111,126943] 8662658) : False := by
  apply step h st 8662658 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
