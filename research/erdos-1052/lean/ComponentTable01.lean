import ComponentTable00

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r967 {n : ℕ} (h : High n) (st : State n [127,61,31,25,13,11,7,3] [127,61,25,11] 128) : False := by
  apply step h st 763 10 [37] [199,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r968 h child
  · subst p; exact r972 h child

theorem r966 {n : ℕ} (h : High n) (st : State n [61,31,25,13,11,7,3] [61,25,11] 62) : False := by
  apply step h st 425 9 [] [127,199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r967 h child
  · subst p; exact r973 h child

theorem r965 {n : ℕ} (h : High n) (st : State n [991,397,199,43,31,25,13,11,7,3] [991,397,43] 992) : False := by
  apply step h st 1203 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r964 {n : ℕ} (h : High n) (st : State n [397,199,43,31,25,13,11,7,3] [397,43,31] 398) : False := by
  apply step h st 1073 11 [] [991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r965 h child

theorem r963 {n : ℕ} (h : High n) (st : State n [199,43,31,25,13,11,7,3] [199,43,31] 200) : False := by
  apply step h st 845 10 [] [397]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r964 h child

theorem r962 {n : ℕ} (h : High n) (st : State n [991,127,43,31,25,13,11,7,3] [991,127,43,25] 992) : False := by
  apply step h st 1500 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r961 {n : ℕ} (h : High n) (st : State n [991,199,127,43,31,25,13,11,7,3] [991,199,127,43] 992) : False := by
  apply step h st 4013 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r960 {n : ℕ} (h : High n) (st : State n [7873,397,199,127,43,31,25,13,11,7,3] [7873,397,43] 7874) : False := by
  apply step h st 7874 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r959 {n : ℕ} (h : High n) (st : State n [8191,5503,397,199,127,43,31,25,13,11,7,3] [8191,5503,397,127,31] 8192) : False := by
  apply step h st 11863 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r958 {n : ℕ} (h : High n) (st : State n [8191,7873,5503,397,199,127,43,31,25,13,11,7,3] [8191,7873,5503,397] 8192) : False := by
  apply step h st 11395 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r957 {n : ℕ} (h : High n) (st : State n [7873,5503,397,199,127,43,31,25,13,11,7,3] [7873,5503,397] 7874) : False := by
  apply step h st 8509 14 [] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r958 h child

theorem r956 {n : ℕ} (h : High n) (st : State n [5503,397,199,127,43,31,25,13,11,7,3] [5503,397,127,31] 5504) : False := by
  apply step h st 9215 14 [] [7873,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r957 h child
  · subst p; exact r959 h child

theorem r955 {n : ℕ} (h : High n) (st : State n [8191,3967,397,199,127,43,31,25,13,11,7,3] [8191,3967,397,127,43] 8192) : False := by
  apply step h st 12615 14 [163] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r954 {n : ℕ} (h : High n) (st : State n [12703,8191,7933,3967,397,199,127,43,31,25,13,11,7,3] [12703,8191,7933,127,43] 12704) : False := by
  apply step h st 15469 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r953 {n : ℕ} (h : High n) (st : State n [8191,7933,3967,397,199,127,43,31,25,13,11,7,3] [8191,7933,397,127,43] 8192) : False := by
  apply step h st 14231 14 [163] [12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r954 h child

theorem r952 {n : ℕ} (h : High n) (st : State n [7933,3967,397,199,127,43,31,25,13,11,7,3] [7933,397,127,43] 7934) : False := by
  apply step h st 10852 14 [] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r953 h child

theorem r951 {n : ℕ} (h : High n) (st : State n [16381,12703,8191,5503,3967,397,199,127,43,31,25,13,11,7,3] [16381,12703,5503,3967,127] 16382) : False := by
  apply step h st 17758 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r950 {n : ℕ} (h : High n) (st : State n [12703,8191,5503,3967,397,199,127,43,31,25,13,11,7,3] [12703,8191,5503,3967,127] 12704) : False := by
  apply step h st 16482 15 [] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r951 h child

theorem r949 {n : ℕ} (h : High n) (st : State n [8191,5503,3967,397,199,127,43,31,25,13,11,7,3] [8191,5503,3967,397,127] 8192) : False := by
  apply step h st 15084 14 [] [12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r950 h child

theorem r948 {n : ℕ} (h : High n) (st : State n [12703,7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [12703,7933,5503,127] 12704) : False := by
  apply step h st 14194 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r947 {n : ℕ} (h : High n) (st : State n [16381,8191,7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [16381,7933,5503,397,127] 16382) : False := by
  apply step h st 18892 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r946 {n : ℕ} (h : High n) (st : State n [16381,12703,8191,7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [16381,12703,7933,5503,127] 16382) : False := by
  apply step h st 21138 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r945 {n : ℕ} (h : High n) (st : State n [12703,8191,7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [12703,8191,7933,5503,127] 12704) : False := by
  apply step h st 19354 15 [] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r946 h child

theorem r944 {n : ℕ} (h : High n) (st : State n [8191,7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [8191,7933,5503,397,127] 8192) : False := by
  apply step h st 17455 15 [] [12703,16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r945 h child
  · subst p; exact r947 h child

theorem r943 {n : ℕ} (h : High n) (st : State n [7933,5503,3967,397,199,127,43,31,25,13,11,7,3] [7933,5503,397,127] 7934) : False := by
  apply step h st 12985 14 [] [8191,12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r944 h child
  · subst p; exact r948 h child

theorem r942 {n : ℕ} (h : High n) (st : State n [5503,3967,397,199,127,43,31,25,13,11,7,3] [5503,3967,397,127] 5504) : False := by
  apply step h st 11427 14 [] [7933,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r943 h child
  · subst p; exact r949 h child

theorem r941 {n : ℕ} (h : High n) (st : State n [3967,397,199,127,43,31,25,13,11,7,3] [3967,397,127,43] 3968) : False := by
  apply step h st 9742 14 [239] [5503,7933,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r942 h child
  · subst p; exact r952 h child
  · subst p; exact r955 h child

theorem r940 {n : ℕ} (h : High n) (st : State n [12703,991,397,199,127,43,31,25,13,11,7,3] [12703,991,127,43] 12704) : False := by
  apply step h st 30250 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r939 {n : ℕ} (h : High n) (st : State n [34141,8191,991,397,199,127,43,31,25,13,11,7,3] [34141,8191,991,127] 34142) : False := by
  apply step h st 37032 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r938 {n : ℕ} (h : High n) (st : State n [34141,16381,8191,991,397,199,127,43,31,25,13,11,7,3] [34141,16381,991,127] 34142) : False := by
  apply step h st 45627 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r937 {n : ℕ} (h : High n) (st : State n [34141,32761,16381,8191,991,397,199,127,43,31,25,13,11,7,3] [34141,32761,991,127] 34142) : False := by
  apply step h st 51617 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r936 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,991,397,199,127,43,31,25,13,11,7,3] [32761,991,397,127,43] 32762) : False := by
  apply step h st 53482 16 [] [34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r937 h child

theorem r935 {n : ℕ} (h : High n) (st : State n [16381,8191,991,397,199,127,43,31,25,13,11,7,3] [16381,991,397,127,43] 16382) : False := by
  apply step h st 47897 16 [1669] [32761,34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r936 h child
  · subst p; exact r938 h child

theorem r934 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,12703,8191,991,397,199,127,43,31,25,13,11,7,3] [65521,12703,991,127,43] 65522) : False := by
  apply step h st 83437 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r933 {n : ℕ} (h : High n) (st : State n [32761,16381,12703,8191,991,397,199,127,43,31,25,13,11,7,3] [32761,12703,991,127,43] 32762) : False := by
  apply step h st 76480 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r934 h child

theorem r932 {n : ℕ} (h : High n) (st : State n [16381,12703,8191,991,397,199,127,43,31,25,13,11,7,3] [16381,12703,991,127,43] 16382) : False := by
  apply step h st 65550 17 [1669] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r933 h child

theorem r931 {n : ℕ} (h : High n) (st : State n [12703,8191,991,397,199,127,43,31,25,13,11,7,3] [12703,8191,991,127,43] 12704) : False := by
  apply step h st 50980 16 [1669] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r932 h child

theorem r930 {n : ℕ} (h : High n) (st : State n [8191,991,397,199,127,43,31,25,13,11,7,3] [8191,991,397,127,43] 8192) : False := by
  apply step h st 39622 16 [163,1669] [12703,16381,34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r931 h child
  · subst p; exact r935 h child
  · subst p; exact r939 h child

theorem r929 {n : ℕ} (h : High n) (st : State n [34141,7927,991,397,199,127,43,31,25,13,11,7,3] [34141,7927,127] 34142) : False := by
  apply step h st 34142 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r928 {n : ℕ} (h : High n) (st : State n [12703,7927,991,397,199,127,43,31,25,13,11,7,3] [12703,7927,127,43] 12704) : False := by
  apply step h st 44354 16 [191] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r927 {n : ℕ} (h : High n) (st : State n [34141,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [34141,8191,7927,127] 34142) : False := by
  apply step h st 60635 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r926 {n : ℕ} (h : High n) (st : State n [68281,34141,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [68281,16381,7927,127] 68282) : False := by
  apply step h st 98185 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r925 {n : ℕ} (h : High n) (st : State n [34141,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [34141,16381,7927,127] 34142) : False := by
  apply step h st 87679 17 [] [68281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r926 h child

theorem r924 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [65521,7927,397,127,43] 65522) : False := by
  apply step h st 116310 17 [1061] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r923 {n : ℕ} (h : High n) (st : State n [68281,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [68281,32761,7927,127] 68282) : False := by
  apply step h st 130869 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r922 {n : ℕ} (h : High n) (st : State n [131071,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,65521,34141,7927,127] 131072) : False := by
  apply step h st 167767 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r921 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,131041,34141,7927,127] 131072) : False := by
  apply step h st 184653 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r920 {n : ℕ} (h : High n) (st : State n [131041,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131041,34141,7927,127] 131042) : False := by
  apply step h st 143804 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r921 h child

theorem r919 {n : ℕ} (h : High n) (st : State n [131071,68281,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,68281,65521,7927,127] 131072) : False := by
  apply step h st 203477 18 [8033] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r918 {n : ℕ} (h : High n) (st : State n [131071,131041,68281,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,131041,68281,7927,127] 131072) : False := by
  apply step h st 228860 18 [8033] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r917 {n : ℕ} (h : High n) (st : State n [131041,68281,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131041,68281,7927,127] 131042) : False := by
  apply step h st 174414 18 [8033] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r918 h child

theorem r916 {n : ℕ} (h : High n) (st : State n [68281,65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [68281,65521,7927,127] 68282) : False := by
  apply step h st 157000 18 [8033] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r917 h child
  · subst p; exact r919 h child

theorem r915 {n : ℕ} (h : High n) (st : State n [65521,34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [65521,34141,7927,127] 65522) : False := by
  apply step h st 131755 18 [] [68281,131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r916 h child
  · subst p; exact r920 h child
  · subst p; exact r922 h child

theorem r914 {n : ℕ} (h : High n) (st : State n [34141,32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [34141,32761,7927,127] 34142) : False := by
  apply step h st 112845 17 [] [65521,68281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r915 h child
  · subst p; exact r923 h child

theorem r913 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [32761,7927,397,127,43] 32762) : False := by
  apply step h st 103222 17 [1061] [34141,65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r914 h child
  · subst p; exact r924 h child

theorem r912 {n : ℕ} (h : High n) (st : State n [16381,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [16381,7927,397,127,43] 16382) : False := by
  apply step h st 84260 17 [] [32761,34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r913 h child
  · subst p; exact r925 h child

theorem r911 {n : ℕ} (h : High n) (st : State n [131071,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,16381,12703,7927,127,43] 131072) : False := by
  apply step h st 200486 18 [4723] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r910 {n : ℕ} (h : High n) (st : State n [131071,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,32761,12703,7927,127,43] 131072) : False := by
  apply step h st 324657 19 [4723,8747] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r909 {n : ℕ} (h : High n) (st : State n [131071,65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,65521,12703,7927,127,43] 131072) : False := by
  apply step h st 470303 19 [4723,8747] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r908 {n : ℕ} (h : High n) (st : State n [699007,524287,131071,131041,65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [699007,524287,131071,131041,12703,7927] 699008) : False := by
  apply step h st 699008 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r907 {n : ℕ} (h : High n) (st : State n [524287,131071,131041,65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [524287,131071,131041,12703,7927,127,43] 524288) : False := by
  apply step h st 735229 20 [] [699007]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r908 h child

theorem r906 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131071,131041,12703,7927,127,43] 131072) : False := by
  apply step h st 606302 20 [1913,4723,8747] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r907 h child

theorem r905 {n : ℕ} (h : High n) (st : State n [131041,65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [131041,12703,7927,127,43] 131042) : False := by
  apply step h st 411536 19 [1913,4723,8747] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r906 h child

theorem r904 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [65521,12703,7927,127,43] 65522) : False := by
  apply step h st 336134 19 [673,1061,4723,8747] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r905 h child
  · subst p; exact r909 h child

end UnitaryResearch.ComponentTable
