import ComponentTable13

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r135 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,1073733343,233803903,16777183,126943] 5091590144) : False := by
  apply step h st 12234157692 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r134 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,2147483647,1073733343,233803903,16777183] 5091590144) : False := by
  apply step h st 14989554293 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r133 {n : ℕ} (h : High n) (st : State n [4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,2147483647,1073733343,233803903,16777183,155383] 4159668224) : False := by
  apply step h st 12660107962 34 [464773,505286279] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r134 h child

theorem r132 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,233803903,16777183,155383,126943] 2147483648) : False := by
  apply step h st 10636769716 34 [464773,505286279] [4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r133 h child
  · subst p; exact r135 h child

theorem r131 {n : ℕ} (h : High n) (st : State n [1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,233803903,16777183,155383,126943] 1073733344) : False := by
  apply step h st 7107041414 33 [39796409,126322319] [2147483647,4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r132 h child
  · subst p; exact r136 h child
  · subst p; exact r138 h child

theorem r130 {n : ℕ} (h : High n) (st : State n [259979263,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,233803903,33554167,16777183,155383] 259979264) : False := by
  exact heavy h st (by decide +kernel)

theorem r129 {n : ℕ} (h : High n) (st : State n [233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,16777183,155383,126943] 233803904) : False := by
  apply step h st 4825577281 33 [2304167,8600659,39796409,126322319] [259979263,1073733343,2147483647,4159668223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r130 h child
  · subst p; exact r131 h child
  · subst p; exact r139 h child
  · subst p; exact r143 h child

theorem r128 {n : ℕ} (h : High n) (st : State n [116916223,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,16777183,155383,126943,8191] 116916224) : False := by
  exact heavy h st (by decide +kernel)

theorem r127 {n : ℕ} (h : High n) (st : State n [33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,16777183,155383,126943,8191,223] 33554168) : False := by
  apply step h st 2228941289 32 [74471,554551,959603,2304167,3013079,3947549,8600659,126322319,143896891] [116916223,233803903,259979263,1073733343,1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r128 h child
  · subst p; exact r129 h child
  · subst p; exact r145 h child
  · subst p; exact r156 h child
  · subst p; exact r160 h child
  · subst p; exact r162 h child

theorem r126 {n : ℕ} (h : High n) (st : State n [16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,4194271,155383,126943,8191,223] 16777184) : False := by
  apply step h st 432656325 29 [74471,554551,586099,959603,3013079,8600659] [33554167,116916223,233803903,259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r127 h child
  · subst p; exact r163 h child
  · subst p; exact r165 h child
  · subst p; exact r167 h child

theorem r125 {n : ℕ} (h : High n) (st : State n [233803903,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,16248703,4194271,524287,155383] 233803904) : False := by
  apply step h st 455060307 29 [8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r124 {n : ℕ} (h : High n) (st : State n [116916223,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16248703,4194271,524287,155383,8191] 116916224) : False := by
  apply step h st 604021833 30 [58057,586099,2304167,8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r123 {n : ℕ} (h : High n) (st : State n [2147483647,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,33554167,16248703,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 3770404923 32 [34965533,287758651] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r122 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,33554167,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 4192661712 32 [34965533,287758651] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r121 {n : ℕ} (h : High n) (st : State n [2079833983,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,33554167,524287,155383,8191,223] 2079833984) : False := by
  apply step h st 3362137940 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r122 h child

theorem r120 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,33554167,16248703,524287,8191] 2147483648) : False := by
  apply step h st 4132063016 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r119 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1108813087,33554167,524287,8191] 2147483648) : False := by
  apply step h st 4717884952 33 [127807,464773,72795917] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r118 {n : ℕ} (h : High n) (st : State n [2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1108813087,33554167,524287,8191] 2079833984) : False := by
  apply step h st 3629753270 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r119 h child

theorem r117 {n : ℕ} (h : High n) (st : State n [1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,33554167,16248703,524287,8191] 1108813088) : False := by
  apply step h st 3227428288 32 [] [2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r118 h child
  · subst p; exact r120 h child

theorem r116 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,16248703,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 4684214807 33 [127807,228869,464773,34965533,72795917,287758651] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r115 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,2079833983,1073733343,524287,8191,223] 5091590144) : False := by
  apply step h st 5686335635 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r114 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1073733343,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 5354138308 33 [127807,228869,464773,34965533,72795917,287758651] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r115 h child

theorem r113 {n : ℕ} (h : High n) (st : State n [2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1073733343,524287,155383,8191,223] 2079833984) : False := by
  apply step h st 4180223220 32 [34965533,287758651] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r114 h child

theorem r112 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,16248703,524287,8191] 2147483648) : False := by
  apply step h st 5440644866 33 [127807,464773,72795917] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r111 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1108813087,1073733343,524287,8191] 2147483648) : False := by
  apply step h st 6504011491 33 [127807,464773,72795917] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r110 {n : ℕ} (h : High n) (st : State n [2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1108813087,1073733343,524287,8191] 2079833984) : False := by
  apply step h st 4785209806 33 [127807,72795917] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r111 h child

theorem r109 {n : ℕ} (h : High n) (st : State n [1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,16248703,524287,8191] 1108813088) : False := by
  apply step h st 4109803200 32 [] [2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r110 h child
  · subst p; exact r112 h child

theorem r108 {n : ℕ} (h : High n) (st : State n [1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,16248703,524287,155383,8191,223] 1073733344) : False := by
  apply step h st 3713714912 32 [143896891] [1108813087,2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r109 h child
  · subst p; exact r113 h child
  · subst p; exact r116 h child

theorem r107 {n : ℕ} (h : High n) (st : State n [5091590143,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,233803903,33554167,16248703,524287] 5091590144) : False := by
  apply step h st 18272147074 35 [1010572559] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r106 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,233803903,33554167,16248703,524287] 5091590144) : False := by
  apply step h st 53238888406 36 [144956303,1010572559] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r105 {n : ℕ} (h : High n) (st : State n [2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,233803903,33554167,16248703,524287,155383] 2147483648) : False := by
  apply step h st 32197402777 35 [464773,72795917,1010572559] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r106 h child

theorem r104 {n : ℕ} (h : High n) (st : State n [5091590143,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2079833983,233803903,33554167,524287] 5091590144) : False := by
  apply step h st 49056387107 36 [144956303,1010572559,1512606533] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r103 {n : ℕ} (h : High n) (st : State n [478830393343,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [478830393343,2147483647,2079833983,33554167,524287,155383] 478830393344) : False := by
  apply step h st 1139725879623 41 [59247481397] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r102 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,2079833983,233803903,33554167,524287] 5091590144) : False := by
  exact heavy h st (by decide +kernel)

theorem r101 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,233803903,33554167,524287,155383] 2147483648) : False := by
  apply step h st 992132051194 40 [464773,3288479,72795917,1010572559,1512606533,3479439697,20478365371,59247481397] [5091590143,478830393343]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r102 h child
  · subst p; exact r103 h child

theorem r100 {n : ℕ} (h : High n) (st : State n [2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,233803903,33554167,524287,155383] 2079833984) : False := by
  apply step h st 29058413608 35 [72795917,1010572559,1512606533] [2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r101 h child
  · subst p; exact r104 h child

theorem r99 {n : ℕ} (h : High n) (st : State n [5091590143,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,233803903,16248703,524287] 5091590144) : False := by
  exact heavy h st (by decide +kernel)

theorem r98 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,233803903,16248703,524287,155383] 2147483648) : False := by
  exact heavy h st (by decide +kernel)

theorem r97 {n : ℕ} (h : High n) (st : State n [2079833983,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1073733343,233803903,524287,155383] 2079833984) : False := by
  exact heavy h st (by decide +kernel)

theorem r96 {n : ℕ} (h : High n) (st : State n [1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,233803903,16248703,524287,155383] 1073733344) : False := by
  apply step h st 447772899332 39 [3288479,39796409,72795917,505286279] [2079833983,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r97 h child
  · subst p; exact r98 h child
  · subst p; exact r99 h child

theorem r95 {n : ℕ} (h : High n) (st : State n [233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,16248703,524287,155383] 233803904) : False := by
  apply step h st 14544007253 34 [2304167,8600659,39796409,72795917] [1073733343,2079833983,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r96 h child
  · subst p; exact r100 h child
  · subst p; exact r105 h child
  · subst p; exact r107 h child

theorem r94 {n : ℕ} (h : High n) (st : State n [116916223,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,16248703,524287,155383,8191] 116916224) : False := by
  exact heavy h st (by decide +kernel)

theorem r93 {n : ℕ} (h : High n) (st : State n [33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,16248703,524287,155383,8191,223] 33554168) : False := by
  apply step h st 3053619069 32 [58057,554551,2304167,3013079,3947549,8277239,8600659,17987077,143896891] [116916223,233803903,1073733343,1108813087,2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r94 h child
  · subst p; exact r95 h child
  · subst p; exact r108 h child
  · subst p; exact r117 h child
  · subst p; exact r121 h child
  · subst p; exact r123 h child

theorem r92 {n : ℕ} (h : High n) (st : State n [16777183,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,4194271,155383,8191,223] 16777184) : False := by
  exact heavy h st (by decide +kernel)

theorem r91 {n : ℕ} (h : High n) (st : State n [16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,524287,155383,8191,223] 16248704) : False := by
  apply step h st 456591795 29 [10957,58057,554551,586099,3013079,8600659,17987077] [16777183,33554167,116916223,233803903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r92 h child
  · subst p; exact r93 h child
  · subst p; exact r124 h child
  · subst p; exact r125 h child

theorem r90 {n : ℕ} (h : High n) (st : State n [4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,155383,126943,8191,223] 4194272) : False := by
  apply step h st 165656142 28 [10957,178481,394939,429839,554551,586099,959603,3013079] [16248703,16777183,33554167,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r91 h child
  · subst p; exact r126 h child
  · subst p; exact r168 h child
  · subst p; exact r172 h child

theorem r89 {n : ℕ} (h : High n) (st : State n [1048573,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,131071,126943,8191,223] 1048574) : False := by
  exact heavy h st (by decide +kernel)

theorem r88 {n : ℕ} (h : High n) (st : State n [1048447,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,131071,126943,223] 1048448) : False := by
  exact heavy h st (by decide +kernel)

theorem r87 {n : ℕ} (h : High n) (st : State n [524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,131071,126943,8191,223] 524288) : False := by
  apply step h st 47760334 26 [4813,10957,13967,80659,178481,236297,394939,429839] [1048447,1048573,4194271,16248703,16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r88 h child
  · subst p; exact r89 h child
  · subst p; exact r90 h child
  · subst p; exact r173 h child
  · subst p; exact r176 h child

theorem r86 {n : ℕ} (h : High n) (st : State n [262111,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,131071,126943,223] 262112) : False := by
  exact heavy h st (by decide +kernel)

theorem r85 {n : ℕ} (h : High n) (st : State n [155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [155383,131071,126943,8191,223] 155384) : False := by
  apply step h st 6243433 23 [4813,13967,23831,80659] [262111,524287,1048447,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r86 h child
  · subst p; exact r87 h child
  · subst p; exact r177 h child
  · subst p; exact r183 h child

theorem r84 {n : ℕ} (h : High n) (st : State n [131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [131071,126943,19423,8191,223] 131072) : False := by
  apply step h st 1613267 21 [4813,23831,80659] [155383,262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r85 h child
  · subst p; exact r184 h child
  · subst p; exact r243 h child
  · subst p; exact r249 h child

theorem r83 {n : ℕ} (h : High n) (st : State n [126943,19423,8191,3967,607,223,31,19,7,5,3] [126943,19423,8191,223] 126944) : False := by
  apply step h st 735860 20 [] [131071,155383,262111,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r84 h child
  · subst p; exact r250 h child
  · subst p; exact r263 h child
  · subst p; exact r269 h child

theorem r82 {n : ℕ} (h : High n) (st : State n [19423,8191,3967,607,223,31,19,7,5,3] [19423,8191,3967,223] 19424) : False := by
  apply step h st 496176 19 [1679] [126943,131071,155383,262111]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r83 h child
  · subst p; exact r270 h child
  · subst p; exact r334 h child
  · subst p; exact r342 h child

theorem r81 {n : ℕ} (h : High n) (st : State n [1048573,524287,16381,8191,3967,607,223,31,19,7,5,3] [1048573,16381,3967,607,223] 1048574) : False := by
  apply step h st 1190121 21 [83299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r80 {n : ℕ} (h : High n) (st : State n [524287,16381,8191,3967,607,223,31,19,7,5,3] [524287,16381,3967,607,223] 524288) : False := by
  apply step h st 1100872 21 [83299] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r81 h child

theorem r79 {n : ℕ} (h : High n) (st : State n [1769281,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,131071,16381,607] 1769282) : False := by
  apply step h st 1866276 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r78 {n : ℕ} (h : High n) (st : State n [2031103,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [2031103,524287,131071,16381,607,223] 2031104) : False := by
  apply step h st 3481721 22 [8999] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r77 {n : ℕ} (h : High n) (st : State n [1769281,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,524287,131071,16381,607] 1769282) : False := by
  apply step h st 3095585 22 [8999] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r76 {n : ℕ} (h : High n) (st : State n [4194271,2031103,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [4194271,2031103,1048573,16381,607,223] 4194272) : False := by
  apply step h st 4701276 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r75 {n : ℕ} (h : High n) (st : State n [2031103,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [2031103,1048573,131071,16381,607,223] 2031104) : False := by
  apply step h st 4393490 23 [8999] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r76 h child

theorem r74 {n : ℕ} (h : High n) (st : State n [1769281,1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1769281,1048573,131071,16381,607] 1769282) : False := by
  apply step h st 3922784 22 [8999,272197] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r73 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [1048573,131071,16381,3967,607,223] 1048574) : False := by
  apply step h st 3870255 22 [8999,83299] [1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r74 h child
  · subst p; exact r75 h child

theorem r72 {n : ℕ} (h : High n) (st : State n [524287,131071,16381,8191,3967,607,223,31,19,7,5,3] [524287,131071,16381,3967,607,223] 524288) : False := by
  apply step h st 3144796 22 [8999,80659,83299] [1048573,1769281,2031103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r73 h child
  · subst p; exact r77 h child
  · subst p; exact r78 h child

end UnitaryResearch.ComponentTable
