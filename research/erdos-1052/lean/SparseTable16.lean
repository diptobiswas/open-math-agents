import SparseTable15

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r91 {n : ℕ} (h : TestFamily n) (st : State n [16777183,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,4194271,155383,8191,223] 16777184) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r90 {n : ℕ} (h : TestFamily n) (st : State n [16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,524287,155383,8191,223] 16248704) : False := by
  apply step h st 456405142 29 [3,5,7,11,13,23,31,37,229,1531,2239] [16777183,33554167,116916223,233803903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r91 h child
  · subst p
    exact r92 h child
  · subst p
    exact r123 h child
  · subst p
    exact r124 h child

theorem r89 {n : ℕ} (h : TestFamily n) (st : State n [4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,155383,126943,8191,223] 4194272) : False := by
  apply step h st 165631566 28 [3,5,7,11,17,23,31,37,47,59,229,1531] [16248703,16777183,33554167,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r90 h child
  · subst p
    exact r125 h child
  · subst p
    exact r167 h child
  · subst p
    exact r171 h child

theorem r88 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,131071,126943,8191,223] 1048574) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r87 {n : ℕ} (h : TestFamily n) (st : State n [1048447,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,131071,126943,223] 1048448) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r86 {n : ℕ} (h : TestFamily n) (st : State n [524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,131071,126943,8191,223] 524288) : False := by
  apply step h st 47758291 26 [3,5,7,13,17,31,37,47,71,89,211,1531] [1048447,1048573,4194271,16248703,16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq
  · subst p
    exact r87 h child
  · subst p
    exact r88 h child
  · subst p
    exact r89 h child
  · subst p
    exact r172 h child
  · subst p
    exact r175 h child

theorem r85 {n : ℕ} (h : TestFamily n) (st : State n [262111,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,131071,126943,223] 262112) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r84 {n : ℕ} (h : TestFamily n) (st : State n [155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [155383,131071,126943,8191,223] 155384) : False := by
  apply step h st 6243393 23 [3,5,7,11,13,89,211] [262111,524287,1048447,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r85 h child
  · subst p
    exact r86 h child
  · subst p
    exact r176 h child
  · subst p
    exact r182 h child

theorem r83 {n : ℕ} (h : TestFamily n) (st : State n [131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [131071,126943,19423,8191,223] 131072) : False := by
  apply step h st 1613264 21 [3,5,11,13,211] [155383,262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r84 h child
  · subst p
    exact r183 h child
  · subst p
    exact r238 h child
  · subst p
    exact r244 h child

theorem r82 {n : ℕ} (h : TestFamily n) (st : State n [126943,19423,8191,3967,607,223,31,19,7,5,3] [126943,19423,8191,223] 126944) : False := by
  apply step h st 735859 20 [3,5,13] [131071,155383,262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r83 h child
  · subst p
    exact r245 h child
  · subst p
    exact r258 h child
  · subst p
    exact r264 h child

theorem r81 {n : ℕ} (h : TestFamily n) (st : State n [19423,8191,3967,607,223,31,19,7,5,3] [19423,8191,3967,223] 19424) : False := by
  apply step h st 496176 19 [3,5,7,13,17] [126943,131071,155383,262111]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r82 h child
  · subst p
    exact r265 h child
  · subst p
    exact r329 h child
  · subst p
    exact r337 h child

theorem r80 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,16381,8191,3967,607,223,31,19,7,5,3] [1048573,16381,3967,607,223] 1048574) : False := by
  apply step h st 1190119 21 [3,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r79 {n : ℕ} (h : TestFamily n) (st : State n [524287,16381,8191,3967,607,223,31,19,7,5,3] [524287,16381,3967,607,223] 524288) : False := by
  apply step h st 1100871 21 [3,13] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r80 h child

theorem r78 {n : ℕ} (h : TestFamily n) (st : State n [1769281,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,131071,16381,607] 1769282) : False := by
  apply step h st 1866271 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r77 {n : ℕ} (h : TestFamily n) (st : State n [2031103,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [2031103,524287,131071,16381,607,223] 2031104) : False := by
  apply step h st 3481710 22 [3,7,233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r76 {n : ℕ} (h : TestFamily n) (st : State n [1769281,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,524287,131071,16381,607] 1769282) : False := by
  apply step h st 3095575 22 [3,7,233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r75 {n : ℕ} (h : TestFamily n) (st : State n [4194271,2031103,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,16381,607,223] 4194272) : False := by
  apply step h st 4701256 23 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r74 {n : ℕ} (h : TestFamily n) (st : State n [2031103,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,131071,16381,607,223] 2031104) : False := by
  apply step h st 4393473 23 [3,5,7,233] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r75 h child

theorem r73 {n : ℕ} (h : TestFamily n) (st : State n [1769281,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,131071,16381,607] 1769282) : False := by
  apply step h st 3922768 22 [3,5,7,13,233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r72 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1048573,131071,16381,3967,607,223] 1048574) : False := by
  apply step h st 3870241 22 [3,5,7,13,233] [1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r73 h child
  · subst p
    exact r74 h child

theorem r71 {n : ℕ} (h : TestFamily n) (st : State n [524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [524287,131071,16381,3967,607,223] 524288) : False := by
  apply step h st 3144787 22 [3,5,7,13,233] [1048573,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r72 h child
  · subst p
    exact r76 h child
  · subst p
    exact r77 h child

theorem r70 {n : ℕ} (h : TestFamily n) (st : State n [131071,16381,8191,3967,607,223,31,19,7,5,3] [131071,16381,3967,607,223] 131072) : False := by
  apply step h st 2001391 21 [3,5,11,13,19] [524287,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r71 h child
  · subst p
    exact r78 h child

theorem r69 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,126943,16381,8191,3967,607,223,31,19,7,5,3] [1048573,126943,16381,607,223] 1048574) : False := by
  apply step h st 3602665 22 [3,5,7,13,233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r68 {n : ℕ} (h : TestFamily n) (st : State n [524287,126943,16381,8191,3967,607,223,31,19,7,5,3] [524287,126943,16381,607,223] 524288) : False := by
  apply step h st 2892748 22 [3,5,7,13,211,233] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r69 h child

end UnitaryResearch.SparseTable
