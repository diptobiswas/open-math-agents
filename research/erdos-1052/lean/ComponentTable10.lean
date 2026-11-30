import ComponentTable09

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r391 {n : ℕ} (h : High n) (st : State n [223,127,37,19,7,5,3] [223,127,37] 224) : False := by
  exact heavy h st (by decide +kernel)

theorem r390 {n : ℕ} (h : High n) (st : State n [127,37,19,7,5,3] [127,37,7] 128) : False := by
  apply step h st 2627 12 [23,47,89] [223,1777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r391 h child
  · subst p; exact r392 h child

theorem r389 {n : ℕ} (h : High n) (st : State n [73,37,19,7,5,3] [73,7] 74) : False := by
  exact heavy h st (by decide +kernel)

theorem r388 {n : ℕ} (h : High n) (st : State n [37,19,7,5,3] [37,7] 38) : False := by
  apply step h st 688 10 [47] [73,127,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r389 h child
  · subst p; exact r390 h child
  · subst p; exact r393 h child

theorem r387 {n : ℕ} (h : High n) (st : State n [1063,31,19,7,5,3] [1063,31] 1064) : False := by
  apply step h st 1422 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r386 {n : ℕ} (h : High n) (st : State n [1063,991,31,19,7,5,3] [1063,991] 1064) : False := by
  apply step h st 1732 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r385 {n : ℕ} (h : High n) (st : State n [991,31,19,7,5,3] [991,19,7] 992) : False := by
  apply step h st 1799 11 [] [1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r386 h child

theorem r384 {n : ℕ} (h : High n) (st : State n [1213,607,31,19,7,5,3] [1213,31,7] 1214) : False := by
  apply step h st 2440 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r383 {n : ℕ} (h : High n) (st : State n [1213,991,607,31,19,7,5,3] [1213,991,7] 1214) : False := by
  apply step h st 3236 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r382 {n : ℕ} (h : High n) (st : State n [991,607,31,19,7,5,3] [991,607,7] 992) : False := by
  apply step h st 2555 12 [89] [1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r383 h child

theorem r381 {n : ℕ} (h : High n) (st : State n [607,31,19,7,5,3] [607,31,7] 608) : False := by
  apply step h st 2032 11 [] [991,1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r382 h child
  · subst p; exact r384 h child

theorem r380 {n : ℕ} (h : High n) (st : State n [3463,1213,607,433,31,19,7,5,3] [3463,1213] 3464) : False := by
  apply step h st 5318 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r379 {n : ℕ} (h : High n) (st : State n [1213,607,433,31,19,7,5,3] [1213,433] 1214) : False := by
  apply step h st 4462 13 [89] [3463]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r380 h child

theorem r378 {n : ℕ} (h : High n) (st : State n [607,433,31,19,7,5,3] [607,433] 608) : False := by
  apply step h st 3058 12 [89] [1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r379 h child

theorem r377 {n : ℕ} (h : High n) (st : State n [433,31,19,7,5,3] [433,19] 434) : False := by
  apply step h st 1877 11 [] [607]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r378 h child

theorem r376 {n : ℕ} (h : High n) (st : State n [3967,223,31,19,7,5,3] [3967,223,19] 3968) : False := by
  apply step h st 5424 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r375 {n : ℕ} (h : High n) (st : State n [3967,1783,223,31,19,7,5,3] [3967,1783,19] 3968) : False := by
  apply step h st 7794 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r374 {n : ℕ} (h : High n) (st : State n [1783,223,31,19,7,5,3] [1783,31,19] 1784) : False := by
  apply step h st 6515 13 [89,221] [3967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r375 h child

theorem r373 {n : ℕ} (h : High n) (st : State n [8191,991,223,31,19,7,5,3] [8191,991,223,19] 8192) : False := by
  apply step h st 12433 14 [137,229] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r372 {n : ℕ} (h : High n) (st : State n [8191,7927,991,223,31,19,7,5,3] [8191,7927,223,19] 8192) : False := by
  apply step h st 14302 14 [137,229] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r371 {n : ℕ} (h : High n) (st : State n [7927,991,223,31,19,7,5,3] [7927,223,19] 7928) : False := by
  apply step h st 10405 14 [137,229] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r372 h child

theorem r370 {n : ℕ} (h : High n) (st : State n [37657,32761,16381,8191,1783,991,223,31,19,7,5,3] [37657,32761,1783] 37658) : False := by
  apply step h st 37658 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r369 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,1783,991,223,31,19,7,5,3] [32761,1783,991,19] 32762) : False := by
  apply step h st 38343 16 [] [37657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r370 h child

theorem r368 {n : ℕ} (h : High n) (st : State n [16381,8191,1783,991,223,31,19,7,5,3] [16381,1783,991,19] 16382) : False := by
  apply step h st 34936 16 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r369 h child

theorem r367 {n : ℕ} (h : High n) (st : State n [8191,1783,991,223,31,19,7,5,3] [8191,1783,991,19] 8192) : False := by
  apply step h st 29664 15 [137,839] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r368 h child

theorem r366 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,7927,1783,991,223,31,19,7,5,3] [32761,7927,1783,19] 32762) : False := by
  apply step h st 64231 16 [233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r365 {n : ℕ} (h : High n) (st : State n [16381,8191,7927,1783,991,223,31,19,7,5,3] [16381,7927,1783,19] 16382) : False := by
  apply step h st 55211 16 [233] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r366 h child

theorem r364 {n : ℕ} (h : High n) (st : State n [8191,7927,1783,991,223,31,19,7,5,3] [8191,7927,1783,19] 8192) : False := by
  apply step h st 43105 16 [137,191,233,839] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r365 h child

theorem r363 {n : ℕ} (h : High n) (st : State n [7927,1783,991,223,31,19,7,5,3] [7927,1783,19] 7928) : False := by
  apply step h st 24971 15 [137,191,839] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r364 h child

theorem r362 {n : ℕ} (h : High n) (st : State n [1783,991,223,31,19,7,5,3] [1783,991,19] 1784) : False := by
  apply step h st 18990 15 [89,137,221,839] [7927,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r363 h child
  · subst p; exact r367 h child

theorem r361 {n : ℕ} (h : High n) (st : State n [991,223,31,19,7,5,3] [991,223,19] 992) : False := by
  apply step h st 9198 14 [89,221,229] [1783,7927,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r362 h child
  · subst p; exact r371 h child
  · subst p; exact r373 h child

theorem r360 {n : ℕ} (h : High n) (st : State n [19423,607,223,31,19,7,5,3] [19423,223,31] 19424) : False := by
  apply step h st 25107 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r359 {n : ℕ} (h : High n) (st : State n [19423,8191,607,223,31,19,7,5,3] [19423,8191,223,31] 19424) : False := by
  apply step h st 43442 16 [1679] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r358 {n : ℕ} (h : High n) (st : State n [37633,16381,8191,607,223,31,19,7,5,3] [37633,16381,223] 37634) : False := by
  apply step h st 41650 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r357 {n : ℕ} (h : High n) (st : State n [37633,32761,16381,8191,607,223,31,19,7,5,3] [37633,32761,223] 37634) : False := by
  apply step h st 47716 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r356 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,607,223,31,19,7,5,3] [32761,607,223,31] 32762) : False := by
  apply step h st 50816 16 [] [37633]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r357 h child

theorem r355 {n : ℕ} (h : High n) (st : State n [65521,63487,32761,19423,16381,8191,607,223,31,19,7,5,3] [65521,63487,19423,223] 65522) : False := by
  apply step h st 78100 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r354 {n : ℕ} (h : High n) (st : State n [63487,32761,19423,16381,8191,607,223,31,19,7,5,3] [63487,32761,19423,223] 63488) : False := by
  apply step h st 71043 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r355 h child

theorem r353 {n : ℕ} (h : High n) (st : State n [32761,19423,16381,8191,607,223,31,19,7,5,3] [32761,19423,223,31] 32762) : False := by
  apply step h st 64983 16 [1907] [63487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r354 h child

theorem r352 {n : ℕ} (h : High n) (st : State n [19423,16381,8191,607,223,31,19,7,5,3] [19423,16381,223,31] 19424) : False := by
  apply step h st 55766 16 [1679,1907] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r353 h child

theorem r351 {n : ℕ} (h : High n) (st : State n [16381,8191,607,223,31,19,7,5,3] [16381,607,223,31] 16382) : False := by
  apply step h st 45000 16 [1679] [19423,32761,37633]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r352 h child
  · subst p; exact r356 h child
  · subst p; exact r358 h child

theorem r350 {n : ℕ} (h : High n) (st : State n [8191,607,223,31,19,7,5,3] [8191,607,223,31] 8192) : False := by
  apply step h st 36618 16 [269,1679] [16381,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r351 h child
  · subst p; exact r359 h child

theorem r349 {n : ℕ} (h : High n) (st : State n [19423,3967,607,223,31,19,7,5,3] [19423,3967,223] 19424) : False := by
  apply step h st 68371 17 [1679] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r348 {n : ℕ} (h : High n) (st : State n [131071,8191,3967,607,223,31,19,7,5,3] [131071,8191,3967,607,223] 131072) : False := by
  apply step h st 205763 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r347 {n : ℕ} (h : High n) (st : State n [131071,126943,8191,3967,607,223,31,19,7,5,3] [131071,126943,8191,607,223] 131072) : False := by
  apply step h st 232706 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r346 {n : ℕ} (h : High n) (st : State n [126943,8191,3967,607,223,31,19,7,5,3] [126943,8191,607,223] 126944) : False := by
  apply step h st 177014 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r347 h child

theorem r345 {n : ℕ} (h : High n) (st : State n [524287,262111,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,19423,3967,223] 524288) : False := by
  apply step h st 758296 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r344 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,19423,3967,223] 524288) : False := by
  apply step h st 845673 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r343 {n : ℕ} (h : High n) (st : State n [524221,262111,19423,8191,3967,607,223,31,19,7,5,3] [524221,19423,3967,223] 524222) : False := by
  apply step h st 649977 20 [] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r344 h child

theorem r342 {n : ℕ} (h : High n) (st : State n [262111,19423,8191,3967,607,223,31,19,7,5,3] [262111,19423,3967,223] 262112) : False := by
  apply step h st 589108 20 [] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r343 h child
  · subst p; exact r345 h child

theorem r341 {n : ℕ} (h : High n) (st : State n [524287,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,8191,3967,223] 524288) : False := by
  apply step h st 883730 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r340 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,3967,223] 1048574) : False := by
  apply step h st 1264326 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r339 {n : ℕ} (h : High n) (st : State n [524287,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,3967,223] 524288) : False := by
  apply step h st 1164070 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r340 h child

theorem r338 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,3967,223] 1048574) : False := by
  apply step h st 1527466 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r337 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,3967,223] 524288) : False := by
  apply step h st 1383511 21 [13967,61673] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r338 h child

theorem r336 {n : ℕ} (h : High n) (st : State n [524221,262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,3967,223] 524222) : False := by
  apply step h st 997794 20 [] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r337 h child

theorem r335 {n : ℕ} (h : High n) (st : State n [262111,155383,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,3967,223] 262112) : False := by
  apply step h st 861196 20 [] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r336 h child
  · subst p; exact r339 h child

theorem r334 {n : ℕ} (h : High n) (st : State n [155383,19423,8191,3967,607,223,31,19,7,5,3] [155383,8191,3967,223] 155384) : False := by
  apply step h st 676084 20 [] [262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r335 h child
  · subst p; exact r341 h child

theorem r333 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,131071,19423,8191,3967,223] 1048574) : False := by
  apply step h st 1168350 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r332 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,131071,19423,3967,223] 1048574) : False := by
  apply step h st 1255814 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r331 {n : ℕ} (h : High n) (st : State n [1048447,524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,131071,19423,3967,223] 1048448) : False := by
  apply step h st 1168359 21 [80659] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r332 h child

theorem r330 {n : ℕ} (h : High n) (st : State n [524287,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,131071,19423,8191,3967,223] 524288) : False := by
  apply step h st 1092284 21 [80659] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r331 h child
  · subst p; exact r333 h child

theorem r329 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,131071,19423,3967,223] 1048574) : False := by
  apply step h st 1619537 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r328 {n : ℕ} (h : High n) (st : State n [524287,262111,131071,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,131071,19423,3967,223] 524288) : False := by
  apply step h st 1476963 21 [80659] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r329 h child

end UnitaryResearch.ComponentTable
