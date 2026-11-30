import ComponentRules

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r1031 {n : ℕ} (h : High n) (st : State n [7] [7] 8) : False := by
  apply step h st 12 4 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1030 {n : ℕ} (h : High n) (st : State n [11,3] [11] 12) : False := by
  apply step h st 20 5 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1029 {n : ℕ} (h : High n) (st : State n [31,23,7,3] [31,23,7] 32) : False := by
  apply step h st 52 6 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1028 {n : ℕ} (h : High n) (st : State n [23,7,3] [23,7] 24) : False := by
  apply step h st 36 6 [] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1029 h child

theorem r1027 {n : ℕ} (h : High n) (st : State n [61,47,31,13,7,3] [61,47,13] 62) : False := by
  apply step h st 79 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1026 {n : ℕ} (h : High n) (st : State n [47,31,13,7,3] [47,31,13] 48) : False := by
  apply step h st 70 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1027 h child

theorem r1025 {n : ℕ} (h : High n) (st : State n [31,13,7,3] [31,13,3] 32) : False := by
  apply step h st 61 6 [] [47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1026 h child

theorem r1024 {n : ℕ} (h : High n) (st : State n [47,25,13,7,3] [47,25] 48) : False := by
  apply step h st 59 6 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1023 {n : ℕ} (h : High n) (st : State n [61,31,25,13,7,3] [61,25,3] 62) : False := by
  apply step h st 91 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1022 {n : ℕ} (h : High n) (st : State n [61,47,31,25,13,7,3] [61,47,25] 62) : False := by
  apply step h st 113 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1021 {n : ℕ} (h : High n) (st : State n [47,31,25,13,7,3] [47,31,25] 48) : False := by
  apply step h st 95 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1022 h child

theorem r1020 {n : ℕ} (h : High n) (st : State n [31,25,13,7,3] [31,25,3] 32) : False := by
  apply step h st 80 7 [] [47,61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1021 h child
  · subst p; exact r1023 h child

theorem r1019 {n : ℕ} (h : High n) (st : State n [25,13,7,3] [25,3] 26) : False := by
  apply step h st 51 6 [] [31,47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1020 h child
  · subst p; exact r1024 h child

theorem r1018 {n : ℕ} (h : High n) (st : State n [61,31,23,13,7,3] [61,23,13] 62) : False := by
  apply step h st 94 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1017 {n : ℕ} (h : High n) (st : State n [31,23,13,7,3] [31,23,13] 32) : False := by
  apply step h st 82 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1018 h child

theorem r1016 {n : ℕ} (h : High n) (st : State n [199,127,61,31,25,23,13,7,3] [199,127,61,23] 200) : False := by
  apply step h st 218 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1015 {n : ℕ} (h : High n) (st : State n [127,61,31,25,23,13,7,3] [127,61,25,23] 128) : False := by
  apply step h st 200 8 [] [199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1016 h child

theorem r1014 {n : ℕ} (h : High n) (st : State n [241,199,127,121,61,31,25,23,13,7,3] [241,199,127,23] 242) : False := by
  apply step h st 281 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1013 {n : ℕ} (h : High n) (st : State n [199,127,121,61,31,25,23,13,7,3] [199,127,121,23] 200) : False := by
  apply step h st 256 9 [] [241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1014 h child

theorem r1012 {n : ℕ} (h : High n) (st : State n [127,121,61,31,25,23,13,7,3] [127,121,25,23] 128) : False := by
  apply step h st 232 8 [] [199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1013 h child

theorem r1011 {n : ℕ} (h : High n) (st : State n [121,61,31,25,23,13,7,3] [121,25,23] 122) : False := by
  apply step h st 168 8 [] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1012 h child

theorem r1010 {n : ℕ} (h : High n) (st : State n [61,31,25,23,13,7,3] [61,25,23] 62) : False := by
  apply step h st 148 8 [] [121,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1011 h child
  · subst p; exact r1015 h child

theorem r1009 {n : ℕ} (h : High n) (st : State n [31,25,23,13,7,3] [31,25,23] 32) : False := by
  apply step h st 120 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1010 h child

theorem r1008 {n : ℕ} (h : High n) (st : State n [25,23,13,7,3] [25,23] 26) : False := by
  apply step h st 70 7 [] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1009 h child

theorem r1007 {n : ℕ} (h : High n) (st : State n [23,13,7,3] [23,13] 24) : False := by
  apply step h st 53 6 [] [25,31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1008 h child
  · subst p; exact r1017 h child

theorem r1006 {n : ℕ} (h : High n) (st : State n [13,7,3] [13,3] 14) : False := by
  apply step h st 41 6 [] [23,25,31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r1007 h child
  · subst p; exact r1019 h child
  · subst p; exact r1025 h child

theorem r1005 {n : ℕ} (h : High n) (st : State n [43,11,7,3] [43,7] 44) : False := by
  apply step h st 50 6 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1004 {n : ℕ} (h : High n) (st : State n [61,31,11,7,3] [61,11,7] 62) : False := by
  apply step h st 74 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1003 {n : ℕ} (h : High n) (st : State n [61,43,31,11,7,3] [61,43,7] 62) : False := by
  apply step h st 89 7 [17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r1002 {n : ℕ} (h : High n) (st : State n [43,31,11,7,3] [43,31,7] 44) : False := by
  apply step h st 78 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r1003 h child

theorem r1001 {n : ℕ} (h : High n) (st : State n [31,11,7,3] [31,11,7] 32) : False := by
  apply step h st 66 7 [] [43,61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1002 h child
  · subst p; exact r1004 h child

theorem r1000 {n : ℕ} (h : High n) (st : State n [43,13,11,7,3] [43,13] 44) : False := by
  apply step h st 92 7 [17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r999 {n : ℕ} (h : High n) (st : State n [127,103,31,13,11,7,3] [127,103,31,11] 128) : False := by
  apply step h st 196 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r998 {n : ℕ} (h : High n) (st : State n [103,31,13,11,7,3] [103,31,11] 104) : False := by
  apply step h st 145 8 [] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r999 h child

theorem r997 {n : ℕ} (h : High n) (st : State n [127,61,31,13,11,7,3] [127,61,13,11] 128) : False := by
  apply step h st 219 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r996 {n : ℕ} (h : High n) (st : State n [127,103,61,31,13,11,7,3] [127,103,61,11] 128) : False := by
  apply step h st 266 9 [41] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r995 {n : ℕ} (h : High n) (st : State n [103,61,31,13,11,7,3] [103,61,11] 104) : False := by
  apply step h st 189 8 [] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r996 h child

theorem r994 {n : ℕ} (h : High n) (st : State n [61,31,13,11,7,3] [61,13,11] 62) : False := by
  apply step h st 160 8 [] [103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r995 h child
  · subst p; exact r997 h child

theorem r993 {n : ℕ} (h : High n) (st : State n [127,43,31,13,11,7,3] [127,43,31,13] 128) : False := by
  apply step h st 250 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r992 {n : ℕ} (h : High n) (st : State n [127,103,43,31,13,11,7,3] [127,103,43,31] 128) : False := by
  apply step h st 312 9 [41] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r991 {n : ℕ} (h : High n) (st : State n [103,43,31,13,11,7,3] [103,43,31] 104) : False := by
  apply step h st 216 8 [41] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r992 h child

theorem r990 {n : ℕ} (h : High n) (st : State n [127,61,43,31,13,11,7,3] [127,61,43,13] 128) : False := by
  apply step h st 376 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r989 {n : ℕ} (h : High n) (st : State n [487,127,103,61,43,31,13,11,7,3] [487,127,103,43] 488) : False := by
  apply step h st 593 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r988 {n : ℕ} (h : High n) (st : State n [127,103,61,43,31,13,11,7,3] [127,103,61,43] 128) : False := by
  apply step h st 539 10 [41] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r989 h child

theorem r987 {n : ℕ} (h : High n) (st : State n [103,61,43,31,13,11,7,3] [103,61,43] 104) : False := by
  apply step h st 333 9 [41] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r988 h child

theorem r986 {n : ℕ} (h : High n) (st : State n [61,43,31,13,11,7,3] [61,43,13] 62) : False := by
  apply step h st 252 8 [17] [103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r987 h child
  · subst p; exact r990 h child

theorem r985 {n : ℕ} (h : High n) (st : State n [43,31,13,11,7,3] [43,31,13] 44) : False := by
  apply step h st 179 8 [17] [61,103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r986 h child
  · subst p; exact r991 h child
  · subst p; exact r993 h child

theorem r984 {n : ℕ} (h : High n) (st : State n [31,13,11,7,3] [31,13,11] 32) : False := by
  apply step h st 127 7 [] [43,61,103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r985 h child
  · subst p; exact r994 h child
  · subst p; exact r998 h child

theorem r983 {n : ℕ} (h : High n) (st : State n [199,127,43,25,13,11,7,3] [199,127,43] 200) : False := by
  apply step h st 281 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r982 {n : ℕ} (h : High n) (st : State n [127,43,25,13,11,7,3] [127,43,25] 128) : False := by
  apply step h st 246 8 [] [199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r983 h child

theorem r981 {n : ℕ} (h : High n) (st : State n [43,25,13,11,7,3] [43,25] 44) : False := by
  apply step h st 166 8 [] [127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r982 h child

theorem r980 {n : ℕ} (h : High n) (st : State n [199,31,25,13,11,7,3] [199,31,11] 200) : False := by
  apply step h st 288 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r979 {n : ℕ} (h : High n) (st : State n [397,199,127,31,25,13,11,7,3] [397,127,31,11] 398) : False := by
  apply step h st 491 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r978 {n : ℕ} (h : High n) (st : State n [199,127,31,25,13,11,7,3] [199,127,31,11] 200) : False := by
  apply step h st 445 9 [] [397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r979 h child

theorem r977 {n : ℕ} (h : High n) (st : State n [127,31,25,13,11,7,3] [127,31,25,11] 128) : False := by
  apply step h st 376 9 [] [199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r978 h child

theorem r976 {n : ℕ} (h : High n) (st : State n [487,199,61,31,25,13,11,7,3] [487,199,11] 488) : False := by
  apply step h st 606 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r975 {n : ℕ} (h : High n) (st : State n [487,397,199,61,31,25,13,11,7,3] [487,397,11] 488) : False := by
  apply step h st 715 10 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r974 {n : ℕ} (h : High n) (st : State n [397,199,61,31,25,13,11,7,3] [397,61,11] 398) : False := by
  apply step h st 624 10 [] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r975 h child

theorem r973 {n : ℕ} (h : High n) (st : State n [199,61,31,25,13,11,7,3] [199,61,11] 200) : False := by
  apply step h st 539 10 [] [397,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r974 h child
  · subst p; exact r976 h child

theorem r972 {n : ℕ} (h : High n) (st : State n [487,127,61,31,25,13,11,7,3] [487,127,25,11] 488) : False := by
  apply step h st 877 10 [37,47] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r971 {n : ℕ} (h : High n) (st : State n [487,199,127,61,31,25,13,11,7,3] [487,199,127,11] 488) : False := by
  apply step h st 1384 11 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r970 {n : ℕ} (h : High n) (st : State n [487,397,199,127,61,31,25,13,11,7,3] [487,397,127,11] 488) : False := by
  apply step h st 1948 11 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r969 {n : ℕ} (h : High n) (st : State n [397,199,127,61,31,25,13,11,7,3] [397,127,61,11] 398) : False := by
  apply step h st 1462 11 [37] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r970 h child

theorem r968 {n : ℕ} (h : High n) (st : State n [199,127,61,31,25,13,11,7,3] [199,127,61,11] 200) : False := by
  apply step h st 1119 11 [37] [397,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r969 h child
  · subst p; exact r971 h child

end UnitaryResearch.ComponentTable
