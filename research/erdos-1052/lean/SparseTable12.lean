import SparseTable11

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r187 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,524221,126943,19423,223] 4194272) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r186 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,131071,126943,19423,223] 1048574) : False := by
  apply step h st 169720413 28 [3,5,7,11,13,17,29,31,41,47,59,71,97,1447,2693] [4194271,8662657,16248703,67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq
  · subst p
    exact r187 h child
  · subst p
    exact r188 h child
  · subst p
    exact r189 h child
  · subst p
    exact r216 h child
  · subst p
    exact r218 h child

theorem r185 {n : ℕ} (h : TestFamily n) (st : State n [524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,131071,126943,19423,223] 524288) : False := by
  apply step h st 15267915 24 [3,5,7,11,13,17,41,47,211] [1048573,4194271,8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r186 h child
  · subst p
    exact r219 h child
  · subst p
    exact r231 h child

theorem r184 {n : ℕ} (h : TestFamily n) (st : State n [524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,131071,126943,19423,223] 524222) : False := by
  apply step h st 4737253 23 [3,5,7,11,13,17,41,211] [524287,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r185 h child
  · subst p
    exact r232 h child

theorem r183 {n : ℕ} (h : TestFamily n) (st : State n [262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,131071,126943,19423,223] 262112) : False := by
  apply step h st 2878947 22 [3,5,7,11,13,211] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r184 h child
  · subst p
    exact r233 h child

theorem r182 {n : ℕ} (h : TestFamily n) (st : State n [4194271,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,155383,126943,8191,223] 4194272) : False := by
  apply step h st 6986202 23 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r181 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048447,155383,126943,223] 4194272) : False := by
  apply step h st 13331313 24 [3,5,7,17,47] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r180 {n : ℕ} (h : TestFamily n) (st : State n [16248703,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,2096893,155383,131071,223] 16248704) : False := by
  apply step h st 18663176 25 [3,7,71] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r179 {n : ℕ} (h : TestFamily n) (st : State n [16248703,4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,2096893,155383,223] 16248704) : False := by
  apply step h st 27358719 25 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r178 {n : ℕ} (h : TestFamily n) (st : State n [4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2096893,155383,126943,223] 4194272) : False := by
  apply step h st 24421591 25 [3,5,7,17,47] [16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r179 h child

theorem r177 {n : ℕ} (h : TestFamily n) (st : State n [2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,155383,131071,126943,223] 2096894) : False := by
  apply step h st 17248099 25 [3,5,7,17,47,71] [4194271,16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r178 h child
  · subst p
    exact r180 h child

theorem r176 {n : ℕ} (h : TestFamily n) (st : State n [1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,131071,126943,223] 1048448) : False := by
  apply step h st 10864677 24 [3,5,7,13,17,47,89] [2096893,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r177 h child
  · subst p
    exact r181 h child

theorem r175 {n : ℕ} (h : TestFamily n) (st : State n [16777183,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,155383,131071,126943,8191,223] 16777184) : False := by
  apply step h st 58094021 26 [3,5,7,31,59] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r174 {n : ℕ} (h : TestFamily n) (st : State n [67108351,16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16777183,16248703,155383,8191,223] 67108352) : False := by
  apply step h st 80413744 27 [3,5,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r173 {n : ℕ} (h : TestFamily n) (st : State n [16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,155383,131071,8191,223] 16777184) : False := by
  apply step h st 74811019 27 [3,5,7,11,23,31] [67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r174 h child

theorem r172 {n : ℕ} (h : TestFamily n) (st : State n [16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,524287,155383,131071,8191,223] 16248704) : False := by
  apply step h st 58505835 26 [3,5,7,31,71,1531] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r173 h child

theorem r171 {n : ℕ} (h : TestFamily n) (st : State n [116916223,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,4194271,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 181721516 28 [3,7,229] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r170 {n : ℕ} (h : TestFamily n) (st : State n [233803903,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,524287,155383,126943] 233803904) : False := by
  apply step h st 233803904 28 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r169 {n : ℕ} (h : TestFamily n) (st : State n [259979263,116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,33554167,524287,155383,8191] 259979264) : False := by
  apply step h st 294129578 29 [3,5,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r168 {n : ℕ} (h : TestFamily n) (st : State n [116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 274705209 29 [3,5,7] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r169 h child

theorem r167 {n : ℕ} (h : TestFamily n) (st : State n [33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,524287,155383,126943,8191,223] 33554168) : False := by
  apply step h st 239530328 28 [3,5,7,11,13,17,23,31,59,3041] [116916223,233803903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r168 h child
  · subst p
    exact r170 h child

theorem r166 {n : ℕ} (h : TestFamily n) (st : State n [259979263,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,16777183,4194271,155383,8191,223] 259979264) : False := by
  apply step h st 482673186 29 [3,5,7,31,37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r165 {n : ℕ} (h : TestFamily n) (st : State n [259979263,233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,233803903,16777183,4194271,155383] 259979264) : False := by
  apply step h st 484904995 29 [3,5,37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r164 {n : ℕ} (h : TestFamily n) (st : State n [233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,16777183,4194271,155383,126943] 233803904) : False := by
  apply step h st 427897766 29 [3,37] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r165 h child

end UnitaryResearch.SparseTable
