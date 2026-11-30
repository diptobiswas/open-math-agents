import SharedTable14

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r72 {n : ℕ} (h : High n) (st : State n [524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [524287,131071,16381,3967,607,223] 524288) : False := by
  apply step h st 3144797 22 [8999,80659,83299] [1048573,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r73 h child
  · subst p; exact r77 h child
  · subst p; exact r78 h child

theorem r71 {n : ℕ} (h : High n) (st : State n [131071,16381,8191,3967,607,223,31,19,7,5,3] [131071,16381,3967,607,223] 131072) : False := by
  apply step h st 2001396 21 [23831,24611,80659,83299] [524287,1769281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r72 h child
  · subst p; exact r79 h child

theorem r70 {n : ℕ} (h : High n) (st : State n [1048573,524287,126943,16381,8191,3967,607,223,31,19,7,5,3] [1048573,126943,16381,607,223] 1048574) : False := by
  apply step h st 3602681 22 [8999,83299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r69 {n : ℕ} (h : High n) (st : State n [524287,126943,16381,8191,3967,607,223,31,19,7,5,3] [524287,126943,16381,607,223] 524288) : False := by
  apply step h st 2892758 22 [4813,8999,83299] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r70 h child

theorem r68 {n : ℕ} (h : High n) (st : State n [131071,126943,16381,8191,3967,607,223,31,19,7,5,3] [131071,126943,16381,607,223] 131072) : False := by
  exact heavy h st (by decide +kernel)

theorem r67 {n : ℕ} (h : High n) (st : State n [126943,16381,8191,3967,607,223,31,19,7,5,3] [126943,16381,607,223] 126944) : False := by
  apply step h st 1778563 21 [4813,24611,83299] [131071,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r68 h child
  · subst p; exact r69 h child

theorem r66 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,3967,607,223,31,19,7,5,3] [32761,3967,607,223] 32762) : False := by
  exact heavy h st (by decide +kernel)

theorem r65 {n : ℕ} (h : High n) (st : State n [19423,16381,8191,3967,607,223,31,19,7,5,3] [19423,16381,3967,223] 19424) : False := by
  exact heavy h st (by decide +kernel)

theorem r64 {n : ℕ} (h : High n) (st : State n [16381,8191,3967,607,223,31,19,7,5,3] [16381,3967,607,223] 16382) : False := by
  apply step h st 820539 20 [1679,24611] [19423,32761,126943,131071,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r65 h child
  · subst p; exact r66 h child
  · subst p; exact r67 h child
  · subst p; exact r71 h child
  · subst p; exact r80 h child

theorem r63 {n : ℕ} (h : High n) (st : State n [8191,3967,607,223,31,19,7,5,3] [8191,3967,607,223] 8192) : False := by
  apply step h st 158586 18 [1679] [16381,19423,126943,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r64 h child
  · subst p; exact r82 h child
  · subst p; exact r347 h child
  · subst p; exact r349 h child

theorem r62 {n : ℕ} (h : High n) (st : State n [131071,7933,3967,607,223,31,19,7,5,3] [131071,7933,607,223] 131072) : False := by
  apply step h st 187297 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r61 {n : ℕ} (h : High n) (st : State n [131071,63463,7933,3967,607,223,31,19,7,5,3] [131071,63463,607,223] 131072) : False := by
  apply step h st 248384 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r60 {n : ℕ} (h : High n) (st : State n [63463,7933,3967,607,223,31,19,7,5,3] [63463,607,223] 63464) : False := by
  apply step h st 178758 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r61 h child

theorem r59 {n : ℕ} (h : High n) (st : State n [524287,155383,19423,7933,3967,607,223,31,19,7,5,3] [524287,155383,7933,223] 524288) : False := by
  apply step h st 1010788 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r58 {n : ℕ} (h : High n) (st : State n [155383,19423,7933,3967,607,223,31,19,7,5,3] [155383,7933,223] 155384) : False := by
  apply step h st 725728 20 [] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r59 h child

theorem r57 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,131071,19423,7933,223] 1048574) : False := by
  apply step h st 1439659 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r56 {n : ℕ} (h : High n) (st : State n [1048573,1015423,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,1015423,131071,19423,223] 1048574) : False := by
  apply step h st 1601883 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r55 {n : ℕ} (h : High n) (st : State n [1015423,524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,524287,131071,19423,223] 1015424) : False := by
  apply step h st 1444283 21 [80659] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r56 h child

theorem r54 {n : ℕ} (h : High n) (st : State n [524287,131071,19423,7933,3967,607,223,31,19,7,5,3] [524287,131071,19423,7933,223] 524288) : False := by
  apply step h st 1311083 21 [80659] [1015423,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r55 h child
  · subst p; exact r57 h child

theorem r53 {n : ℕ} (h : High n) (st : State n [1015423,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,155383,131071,223] 1015424) : False := by
  apply step h st 2323306 22 [13967,80659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r52 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1048573,155383,7933,223] 4194272) : False := by
  apply step h st 4589536 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r51 {n : ℕ} (h : High n) (st : State n [1048573,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,155383,131071,7933,223] 1048574) : False := by
  apply step h st 4256823 23 [13967,321647] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r52 h child

theorem r50 {n : ℕ} (h : High n) (st : State n [4194271,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1015423,524287,155383,223] 4194272) : False := by
  apply step h st 4636862 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r49 {n : ℕ} (h : High n) (st : State n [4194271,1048573,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [4194271,1048573,1015423,155383,223] 4194272) : False := by
  apply step h st 6777670 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r48 {n : ℕ} (h : High n) (st : State n [1048573,1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1048573,1015423,155383,131071,223] 1048574) : False := by
  apply step h st 6076317 23 [13967] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r49 h child

theorem r47 {n : ℕ} (h : High n) (st : State n [1015423,524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [1015423,524287,155383,131071,223] 1015424) : False := by
  apply step h st 4297506 23 [13967,80659] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r48 h child
  · subst p; exact r50 h child

theorem r46 {n : ℕ} (h : High n) (st : State n [524287,155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [524287,155383,131071,7933,223] 524288) : False := by
  apply step h st 3299930 22 [13967,80659] [1015423,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r47 h child
  · subst p; exact r51 h child

theorem r45 {n : ℕ} (h : High n) (st : State n [155383,131071,19423,7933,3967,607,223,31,19,7,5,3] [155383,131071,7933,223] 155384) : False := by
  apply step h st 1951263 21 [13967,23831,80659] [524287,1015423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r46 h child
  · subst p; exact r53 h child

theorem r44 {n : ℕ} (h : High n) (st : State n [131071,19423,7933,3967,607,223,31,19,7,5,3] [131071,19423,7933,223] 131072) : False := by
  apply step h st 953475 20 [23831] [155383,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r45 h child
  · subst p; exact r54 h child

theorem r43 {n : ℕ} (h : High n) (st : State n [1048573,524287,63463,19423,7933,3967,607,223,31,19,7,5,3] [1048573,63463,19423,223] 1048574) : False := by
  apply step h st 7514735 23 [226013,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r42 {n : ℕ} (h : High n) (st : State n [524287,63463,19423,7933,3967,607,223,31,19,7,5,3] [524287,63463,19423,223] 524288) : False := by
  apply step h st 4704888 23 [226013] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r43 h child

theorem r41 {n : ℕ} (h : High n) (st : State n [155383,63463,19423,7933,3967,607,223,31,19,7,5,3] [155383,63463,223] 155384) : False := by
  exact heavy h st (by decide +kernel)

theorem r40 {n : ℕ} (h : High n) (st : State n [131071,63463,19423,7933,3967,607,223,31,19,7,5,3] [131071,63463,19423,223] 131072) : False := by
  exact heavy h st (by decide +kernel)

theorem r39 {n : ℕ} (h : High n) (st : State n [63463,19423,7933,3967,607,223,31,19,7,5,3] [63463,19423,223] 63464) : False := by
  apply step h st 2243215 22 [] [131071,155383,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r40 h child
  · subst p; exact r41 h child
  · subst p; exact r42 h child

theorem r38 {n : ℕ} (h : High n) (st : State n [19423,7933,3967,607,223,31,19,7,5,3] [19423,7933,223] 19424) : False := by
  apply step h st 494684 19 [1679] [63463,131071,155383]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r39 h child
  · subst p; exact r44 h child
  · subst p; exact r58 h child

theorem r37 {n : ℕ} (h : High n) (st : State n [8191,7933,3967,607,223,31,19,7,5,3] [8191,7933,607,223] 8192) : False := by
  exact heavy h st (by decide +kernel)

theorem r36 {n : ℕ} (h : High n) (st : State n [7933,3967,607,223,31,19,7,5,3] [7933,607,223] 7934) : False := by
  apply step h st 139473 18 [1679] [8191,19423,63463,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r37 h child
  · subst p; exact r38 h child
  · subst p; exact r60 h child
  · subst p; exact r62 h child

theorem r35 {n : ℕ} (h : High n) (st : State n [3967,607,223,31,19,7,5,3] [3967,607,223] 3968) : False := by
  apply step h st 50571 16 [1679] [7933,8191,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r36 h child
  · subst p; exact r63 h child
  · subst p; exact r350 h child

theorem r34 {n : ℕ} (h : High n) (st : State n [1783,607,223,31,19,7,5,3] [1783,607,31] 1784) : False := by
  exact heavy h st (by decide +kernel)

theorem r33 {n : ℕ} (h : High n) (st : State n [1213,607,223,31,19,7,5,3] [1213,223,31] 1214) : False := by
  exact heavy h st (by decide +kernel)

theorem r32 {n : ℕ} (h : High n) (st : State n [991,607,223,31,19,7,5,3] [991,607,223] 992) : False := by
  exact heavy h st (by decide +kernel)

theorem r31 {n : ℕ} (h : High n) (st : State n [607,223,31,19,7,5,3] [607,223,31] 608) : False := by
  apply step h st 22233 15 [89,269] [991,1213,1783,3967,8191,19423]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r32 h child
  · subst p; exact r33 h child
  · subst p; exact r34 h child
  · subst p; exact r35 h child
  · subst p; exact r351 h child
  · subst p; exact r361 h child

theorem r30 {n : ℕ} (h : High n) (st : State n [223,31,19,7,5,3] [223,31,19] 224) : False := by
  apply step h st 4772 13 [89,107,221] [607,991,1783,3967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r31 h child
  · subst p; exact r362 h child
  · subst p; exact r375 h child
  · subst p; exact r377 h child

theorem r29 {n : ℕ} (h : High n) (st : State n [151,31,19,7,5,3] [151,31,7] 152) : False := by
  exact heavy h st (by decide +kernel)

theorem r28 {n : ℕ} (h : High n) (st : State n [127,31,19,7,5,3] [127,31,19,7] 128) : False := by
  exact heavy h st (by decide +kernel)

theorem r27 {n : ℕ} (h : High n) (st : State n [61,31,19,7,5,3] [61,19,7] 62) : False := by
  exact heavy h st (by decide +kernel)

theorem r26 {n : ℕ} (h : High n) (st : State n [37,31,19,7,5,3] [37,31,7] 38) : False := by
  exact heavy h st (by decide +kernel)

theorem r25 {n : ℕ} (h : High n) (st : State n [31,19,7,5,3] [31,19,7] 32) : False := by
  apply step h st 1523 11 [107] [37,61,127,151,223,433,607,991,1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e
  · subst p; exact r26 h child
  · subst p; exact r27 h child
  · subst p; exact r28 h child
  · subst p; exact r29 h child
  · subst p; exact r30 h child
  · subst p; exact r378 h child
  · subst p; exact r382 h child
  · subst p; exact r386 h child
  · subst p; exact r388 h child

theorem r24 {n : ℕ} (h : High n) (st : State n [19,7,5,3] [19,7] 20) : False := by
  apply step h st 210 8 [] [31,37,127,151]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r25 h child
  · subst p; exact r389 h child
  · subst p; exact r395 h child
  · subst p; exact r399 h child

theorem r23 {n : ℕ} (h : High n) (st : State n [1279,127,13,7,5,3] [1279,127,13] 1280) : False := by
  apply step h st 1455 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r22 {n : ℕ} (h : High n) (st : State n [1039,127,13,7,5,3] [1039,127] 1040) : False := by
  apply step h st 1195 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r21 {n : ℕ} (h : High n) (st : State n [127,13,7,5,3] [127,13,5] 128) : False := by
  apply step h st 1306 11 [23,29] [1039,1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r22 h child
  · subst p; exact r23 h child

theorem r20 {n : ℕ} (h : High n) (st : State n [1279,103,13,7,5,3] [1279,103] 1280) : False := by
  apply step h st 1582 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r19 {n : ℕ} (h : High n) (st : State n [1279,823,103,13,7,5,3] [1279,823] 1280) : False := by
  apply step h st 2081 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r18 {n : ℕ} (h : High n) (st : State n [823,103,13,7,5,3] [823,5] 824) : False := by
  apply step h st 1730 11 [] [1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r19 h child

theorem r17 {n : ℕ} (h : High n) (st : State n [127,103,13,7,5,3] [127,103,5] 128) : False := by
  exact heavy h st (by decide +kernel)

theorem r16 {n : ℕ} (h : High n) (st : State n [103,13,7,5,3] [103,5] 104) : False := by
  apply step h st 1370 11 [29] [127,823,1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r17 h child
  · subst p; exact r18 h child
  · subst p; exact r20 h child

theorem r15 {n : ℕ} (h : High n) (st : State n [2053,79,13,7,5,3] [2053] 2054) : False := by
  apply step h st 2462 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r14 {n : ℕ} (h : High n) (st : State n [1663,79,13,7,5,3] [1663,79] 1664) : False := by
  apply step h st 3443 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r13 {n : ℕ} (h : High n) (st : State n [8191,1663,631,79,13,7,5,3] [8191,1663,631] 8192) : False := by
  apply step h st 16165 14 [251] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r12 {n : ℕ} (h : High n) (st : State n [1663,631,79,13,7,5,3] [1663,631] 1664) : False := by
  apply step h st 10801 14 [89] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r13 h child

theorem r11 {n : ℕ} (h : High n) (st : State n [631,79,13,7,5,3] [631,13] 632) : False := by
  apply step h st 5963 13 [89] [1663]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r12 h child

theorem r10 {n : ℕ} (h : High n) (st : State n [157,79,13,7,5,3] [157,13] 158) : False := by
  exact heavy h st (by decide +kernel)

theorem r9 {n : ℕ} (h : High n) (st : State n [127,79,13,7,5,3] [127,79,13] 128) : False := by
  exact heavy h st (by decide +kernel)

end UnitaryResearch.SharedTable
