import SparseTable16

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r67 {n : ℕ} (h : TestFamily n) (st : State n [131071,126943,16381,8191,3967,607,223,31,19,7,5,3] [131071,126943,16381,607,223] 131072) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r66 {n : ℕ} (h : TestFamily n) (st : State n [126943,16381,8191,3967,607,223,31,19,7,5,3] [126943,16381,607,223] 126944) : False := by
  apply step h st 1778558 21 [3,5,7,11,13,19,211] [131071,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r67 h child
  · subst p
    exact r68 h child

theorem r65 {n : ℕ} (h : TestFamily n) (st : State n [19423,16381,8191,3967,607,223,31,19,7,5,3] [19423,16381,3967,223] 19424) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r64 {n : ℕ} (h : TestFamily n) (st : State n [16381,8191,3967,607,223,31,19,7,5,3] [16381,3967,607,223] 16382) : False := by
  apply step h st 820538 20 [3,5,7,11,13,17,19,181] [19423,126943,131071,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r65 h child
  · subst p
    exact r66 h child
  · subst p
    exact r70 h child
  · subst p
    exact r79 h child

theorem r63 {n : ℕ} (h : TestFamily n) (st : State n [8191,3967,607,223,31,19,7,5,3] [8191,3967,607,223] 8192) : False := by
  apply step h st 158586 18 [3,5,7,17] [16381,19423,126943,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r64 h child
  · subst p
    exact r81 h child
  · subst p
    exact r341 h child
  · subst p
    exact r343 h child

theorem r62 {n : ℕ} (h : TestFamily n) (st : State n [131071,7933,3967,607,223,31,19,7,5,3] [131071,7933,607,223] 131072) : False := by
  apply step h st 187297 18 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r61 {n : ℕ} (h : TestFamily n) (st : State n [131071,63463,7933,3967,607,223,31,19,7,5,3] [131071,63463,607,223] 131072) : False := by
  apply step h st 248384 18 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r60 {n : ℕ} (h : TestFamily n) (st : State n [63463,7933,3967,607,223,31,19,7,5,3] [63463,607,223] 63464) : False := by
  apply step h st 178758 18 [3,5] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r61 h child

theorem r59 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,19423,7933,3967,607,223,31,19,7,5,3] [524287,155383,7933,223] 524288) : False := by
  apply step h st 1010786 20 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r58 {n : ℕ} (h : TestFamily n) (st : State n [155383,19423,7933,3967,607,223,31,19,7,5,3] [155383,7933,223] 155384) : False := by
  apply step h st 725727 20 [3,5,13] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r59 h child

theorem r57 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,131071,19423,7933,223] 1048574) : False := by
  apply step h st 1439657 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r56 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1015423,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,1015423,131071,19423,223] 1048574) : False := by
  apply step h st 1601880 21 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r55 {n : ℕ} (h : TestFamily n) (st : State n [1015423,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,524287,131071,19423,223] 1015424) : False := by
  apply step h st 1444281 21 [3,13] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r56 h child

theorem r54 {n : ℕ} (h : TestFamily n) (st : State n [524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [524287,131071,19423,7933,223] 524288) : False := by
  apply step h st 1311080 21 [3,5,13] [1015423,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r55 h child
  · subst p
    exact r57 h child

theorem r53 {n : ℕ} (h : TestFamily n) (st : State n [1015423,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,155383,131071,223] 1015424) : False := by
  apply step h st 2323299 22 [3,5,7,13,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r52 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1048573,155383,7933,223] 4194272) : False := by
  apply step h st 4589510 23 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r51 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,155383,131071,7933,223] 1048574) : False := by
  apply step h st 4256801 23 [3,5,7,11,89] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r52 h child

theorem r50 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1015423,524287,155383,223] 4194272) : False := by
  apply step h st 4636836 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r49 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1048573,1015423,155383,223] 4194272) : False := by
  apply step h st 6777613 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r48 {n : ℕ} (h : TestFamily n) (st : State n [1048573,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,1015423,155383,131071,223] 1048574) : False := by
  apply step h st 6076272 23 [3,5,7,89] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r49 h child

theorem r47 {n : ℕ} (h : TestFamily n) (st : State n [1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,524287,155383,131071,223] 1015424) : False := by
  apply step h st 4297483 23 [3,5,7,13,89] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r48 h child
  · subst p
    exact r50 h child

theorem r46 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [524287,155383,131071,7933,223] 524288) : False := by
  apply step h st 3299917 22 [3,5,7,13,89] [1015423,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r47 h child
  · subst p
    exact r51 h child

theorem r45 {n : ℕ} (h : TestFamily n) (st : State n [155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [155383,131071,7933,223] 155384) : False := by
  apply step h st 1951258 21 [3,5,11,13,89] [524287,1015423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r46 h child
  · subst p
    exact r53 h child

theorem r44 {n : ℕ} (h : TestFamily n) (st : State n [131071,19423,7933,3967,607,223,31,19,7,5,3] [131071,19423,7933,223] 131072) : False := by
  apply step h st 953474 20 [3,5,11,13] [155383,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r45 h child
  · subst p
    exact r54 h child

end UnitaryResearch.SparseTable
