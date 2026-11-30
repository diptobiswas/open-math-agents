import SharedTable10

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r328 {n : ℕ} (h : High n) (st : State n [1769281,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,524221,131071,19423] 1769282) : False := by
  apply step h st 1769282 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r327 {n : ℕ} (h : High n) (st : State n [1769281,1048573,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,524221,131071,19423] 1769282) : False := by
  apply step h st 1890213 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r326 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,131071,19423,3967,223] 1048574) : False := by
  apply step h st 2007082 21 [] [1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r327 h child

theorem r325 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,131071,19423,3967,223] 524288) : False := by
  apply step h st 1792627 21 [61673,80659] [1048573,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r326 h child
  · subst p; exact r328 h child

theorem r324 {n : ℕ} (h : High n) (st : State n [524221,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524221,131071,19423,3967,223] 524222) : False := by
  apply step h st 1292372 21 [61673,80659] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r325 h child

theorem r323 {n : ℕ} (h : High n) (st : State n [262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [262111,131071,19423,3967,223] 262112) : False := by
  apply step h st 1098868 21 [23831,80659] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r324 h child
  · subst p; exact r329 h child

theorem r322 {n : ℕ} (h : High n) (st : State n [1048447,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,131071,3967,223] 1048448) : False := by
  apply step h st 1527371 21 [13967,80659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r321 {n : ℕ} (h : High n) (st : State n [1769281,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,155383,131071,8191] 1769282) : False := by
  apply step h st 1830707 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r320 {n : ℕ} (h : High n) (st : State n [2031103,1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,155383,131071,8191,223] 2031104) : False := by
  apply step h st 2364590 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r319 {n : ℕ} (h : High n) (st : State n [1769281,1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,155383,131071,8191] 1769282) : False := by
  apply step h st 2091537 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r318 {n : ℕ} (h : High n) (st : State n [1048573,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,131071,8191,3967,223] 1048574) : False := by
  apply step h st 2204208 22 [13967] [1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r319 h child
  · subst p; exact r320 h child

theorem r317 {n : ℕ} (h : High n) (st : State n [2096893,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,524287,155383,131071,3967,223] 2096894) : False := by
  apply step h st 2359244 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r316 {n : ℕ} (h : High n) (st : State n [2096893,2031103,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,2031103,524287,155383,131071,223] 2096894) : False := by
  apply step h st 2543926 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r315 {n : ℕ} (h : High n) (st : State n [2031103,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048447,524287,155383,131071,223] 2031104) : False := by
  apply step h st 2364630 22 [] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r316 h child

theorem r314 {n : ℕ} (h : High n) (st : State n [1769281,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048447,524287,155383,131071] 1769282) : False := by
  apply step h st 2091572 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r313 {n : ℕ} (h : High n) (st : State n [2096893,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,155383,131071,3967,223] 2096894) : False := by
  apply step h st 2745293 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r312 {n : ℕ} (h : High n) (st : State n [2096893,2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,2031103,1048573,155383,131071,223] 2096894) : False := by
  apply step h st 2998605 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r311 {n : ℕ} (h : High n) (st : State n [2031103,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,1048447,155383,131071,223] 2031104) : False := by
  apply step h st 2752588 22 [] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r312 h child

theorem r310 {n : ℕ} (h : High n) (st : State n [2096893,1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1769281,1048573,155383,131071] 2096894) : False := by
  apply step h st 2660102 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r309 {n : ℕ} (h : High n) (st : State n [1769281,1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,1048447,155383,131071] 1769282) : False := by
  apply step h st 2439087 22 [] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r310 h child

theorem r308 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,155383,131071,3967,223] 1048574) : False := by
  apply step h st 2537647 22 [13967] [1769281,2031103,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r309 h child
  · subst p; exact r311 h child
  · subst p; exact r313 h child

theorem r307 {n : ℕ} (h : High n) (st : State n [1048447,524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,131071,3967,223] 1048448) : False := by
  apply step h st 2204242 22 [13967,80659] [1048573,1769281,2031103,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r308 h child
  · subst p; exact r314 h child
  · subst p; exact r315 h child
  · subst p; exact r317 h child

theorem r306 {n : ℕ} (h : High n) (st : State n [524287,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,131071,8191,3967,223] 524288) : False := by
  apply step h st 1948245 21 [13967,80659] [1048447,1048573,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r307 h child
  · subst p; exact r318 h child
  · subst p; exact r321 h child

theorem r305 {n : ℕ} (h : High n) (st : State n [2031103,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,262111,155383,131071,223] 2031104) : False := by
  apply step h st 2408661 22 [161299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r304 {n : ℕ} (h : High n) (st : State n [1769281,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,262111,155383,131071] 1769282) : False := by
  apply step h st 2090774 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r303 {n : ℕ} (h : High n) (st : State n [2031103,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524287,262111,155383,131071,223] 2031104) : False := by
  apply step h st 4097302 22 [161299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r302 {n : ℕ} (h : High n) (st : State n [1769281,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,262111,155383,131071] 1769282) : False := by
  apply step h st 3653301 22 [161299,272197] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r301 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,262111,155383,3967,223] 4194272) : False := by
  apply step h st 4991802 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r300 {n : ℕ} (h : High n) (st : State n [4194271,2031103,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,262111,155383,223] 4194272) : False := by
  apply step h st 5897721 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r299 {n : ℕ} (h : High n) (st : State n [2031103,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,262111,155383,131071,223] 2031104) : False := by
  apply step h st 5421279 23 [161299] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r300 h child

theorem r298 {n : ℕ} (h : High n) (st : State n [4194271,1769281,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,1048573,262111,155383] 4194272) : False := by
  apply step h st 5302921 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r297 {n : ℕ} (h : High n) (st : State n [1769281,1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,262111,155383,131071] 1769282) : False := by
  apply step h st 4863687 23 [161299,272197] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r298 h child

theorem r296 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,131071,3967,223] 1048574) : False := by
  apply step h st 4646198 23 [13967,161299] [1769281,2031103,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r297 h child
  · subst p; exact r299 h child
  · subst p; exact r301 h child

theorem r295 {n : ℕ} (h : High n) (st : State n [524287,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,131071,3967,223] 524288) : False := by
  apply step h st 3638553 22 [13967,80659,161299] [1048573,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r296 h child
  · subst p; exact r302 h child
  · subst p; exact r303 h child

theorem r294 {n : ℕ} (h : High n) (st : State n [2031103,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524221,155383,131071,223] 2031104) : False := by
  apply step h st 3585359 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r293 {n : ℕ} (h : High n) (st : State n [1769281,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524221,155383,131071] 1769282) : False := by
  apply step h st 3131597 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r292 {n : ℕ} (h : High n) (st : State n [7077127,4194271,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,4194271,524287,524221,155383] 7077128) : False := by
  apply step h st 7077128 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r291 {n : ℕ} (h : High n) (st : State n [4194271,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,524221,155383,3967,223] 4194272) : False := by
  apply step h st 7106873 23 [] [7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r292 h child

theorem r290 {n : ℕ} (h : High n) (st : State n [4194271,2031103,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,524287,524221,155383,223] 4194272) : False := by
  apply step h st 9096084 24 [178481,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r289 {n : ℕ} (h : High n) (st : State n [2031103,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,524287,524221,155383,131071,223] 2031104) : False := by
  apply step h st 8010337 23 [102287,429839] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r290 h child

theorem r288 {n : ℕ} (h : High n) (st : State n [4194271,1769281,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,524287,524221,155383] 4194272) : False := by
  apply step h st 8302984 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r287 {n : ℕ} (h : High n) (st : State n [1769281,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,524287,524221,155383,131071] 1769282) : False := by
  apply step h st 7274386 23 [102287,272197] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r288 h child

theorem r286 {n : ℕ} (h : High n) (st : State n [7077127,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,1048573,524221,155383,131071] 7077128) : False := by
  apply step h st 10037385 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r285 {n : ℕ} (h : High n) (st : State n [7077127,4194271,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [7077127,4194271,1048573,524221,155383] 7077128) : False := by
  apply step h st 12106902 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r284 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,524221,155383,3967,223] 4194272) : False := by
  apply step h st 12329835 24 [178481,429839] [7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r285 h child

theorem r283 {n : ℕ} (h : High n) (st : State n [16248823,4194271,2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [16248823,4194271,1048573,524221,155383,223] 16248824) : False := by
  apply step h st 21511756 25 [11593] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r282 {n : ℕ} (h : High n) (st : State n [4194271,2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,524221,155383,223] 4194272) : False := by
  apply step h st 19867823 25 [11593,178481,429839] [16248823]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r283 h child

theorem r281 {n : ℕ} (h : High n) (st : State n [2031103,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,524221,155383,131071,223] 2031104) : False := by
  apply step h st 15329449 24 [102287,178481,429839] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r282 h child

theorem r280 {n : ℕ} (h : High n) (st : State n [14154247,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [14154247,1048573,524221,155383,131071] 14154248) : False := by
  apply step h st 15551503 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r279 {n : ℕ} (h : High n) (st : State n [14154247,4194271,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [14154247,4194271,1048573,524221,155383] 14154248) : False := by
  apply step h st 21153976 25 [11593] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r278 {n : ℕ} (h : High n) (st : State n [4194271,1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1769281,1048573,524221,155383] 4194272) : False := by
  apply step h st 19113560 25 [11593,178481] [14154247]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r279 h child

theorem r277 {n : ℕ} (h : High n) (st : State n [1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,524221,155383,131071] 1769282) : False := by
  apply step h st 14419838 24 [102287,178481,272197] [4194271,14154247]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r278 h child
  · subst p; exact r280 h child

theorem r276 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,131071,3967,223] 1048574) : False := by
  apply step h st 10416085 24 [13967,102287,178481,429839] [1769281,2031103,4194271,7077127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r277 h child
  · subst p; exact r281 h child
  · subst p; exact r284 h child
  · subst p; exact r286 h child

theorem r275 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,131071,3967,223] 524288) : False := by
  apply step h st 6426317 23 [13967,61673,80659,102287] [1048573,1769281,2031103,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r276 h child
  · subst p; exact r287 h child
  · subst p; exact r289 h child
  · subst p; exact r291 h child

theorem r274 {n : ℕ} (h : High n) (st : State n [524221,262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,131071,3967,223] 524222) : False := by
  apply step h st 3183908 22 [13967,61673,80659] [524287,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r275 h child
  · subst p; exact r293 h child
  · subst p; exact r294 h child

theorem r273 {n : ℕ} (h : High n) (st : State n [262111,155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,131071,3967,223] 262112) : False := by
  apply step h st 2220565 22 [13967,23831,80659,161299] [524221,524287,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r274 h child
  · subst p; exact r295 h child
  · subst p; exact r304 h child
  · subst p; exact r305 h child

theorem r272 {n : ℕ} (h : High n) (st : State n [155383,131071,19423,8191,3967,607,223,31,19,7,5,3] [155383,131071,8191,3967,223] 155384) : False := by
  apply step h st 1383417 21 [13967,23831,80659] [262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r273 h child
  · subst p; exact r306 h child
  · subst p; exact r322 h child

theorem r271 {n : ℕ} (h : High n) (st : State n [131071,19423,8191,3967,607,223,31,19,7,5,3] [131071,19423,8191,3967,223] 131072) : False := by
  apply step h st 845638 20 [23831] [155383,262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r272 h child
  · subst p; exact r323 h child
  · subst p; exact r331 h child

theorem r270 {n : ℕ} (h : High n) (st : State n [524287,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,126943,19423,8191,223] 524288) : False := by
  apply step h st 972215 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r269 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,126943,19423,223] 1048574) : False := by
  apply step h st 1453599 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r268 {n : ℕ} (h : High n) (st : State n [524287,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,126943,19423,223] 524288) : False := by
  apply step h st 1322634 21 [4813] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r269 h child

theorem r267 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,126943,19423,223] 1048574) : False := by
  apply step h st 1812608 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r266 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,126943,19423,223] 524288) : False := by
  apply step h st 1613396 21 [4813,61673] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r267 h child

theorem r265 {n : ℕ} (h : High n) (st : State n [524221,262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,126943,19423,223] 524222) : False := by
  apply step h st 1133712 21 [4813,61673] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r266 h child

end UnitaryResearch.SharedTable
