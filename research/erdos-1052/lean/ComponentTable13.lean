import ComponentTable12

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r199 {n : ℕ} (h : High n) (st : State n [2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,636452863,536866807,116916223,16248703,524221] 2147477504) : False := by
  apply step h st 2984489761 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r200 h child

theorem r198 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,636452863,536866807,116916223,1048573,524221] 2147483648) : False := by
  apply step h st 3688340084 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r197 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,636452863,536866807,116916223,524221] 2147483648) : False := by
  apply step h st 4077396693 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r196 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,636452863,536866807,116916223,524221] 2147477504) : False := by
  apply step h st 3278525415 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r197 h child

theorem r195 {n : ℕ} (h : High n) (st : State n [2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,636452863,536866807,116916223,1048573,524221] 2079833984) : False := by
  apply step h st 2992944841 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r196 h child
  · subst p; exact r198 h child

theorem r194 {n : ℕ} (h : High n) (st : State n [636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,116916223,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2745973582 32 [24967549,37025297,55019399] [2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r195 h child
  · subst p; exact r199 h child
  · subst p; exact r201 h child

theorem r193 {n : ℕ} (h : High n) (st : State n [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,116916223,16248703,1048573,524221,19423] 536866808) : False := by
  apply step h st 2162769703 32 [2304167,24967549,37025297,55019399] [636452863,2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r194 h child
  · subst p; exact r202 h child
  · subst p; exact r206 h child
  · subst p; exact r208 h child

theorem r192 {n : ℕ} (h : High n) (st : State n [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,16248703,1048573,524221,19423] 116916224) : False := by
  apply step h st 1727753429 31 [58057,2304167,10324411,15788303,24967549,55019399] [536866807,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r193 h child
  · subst p; exact r209 h child

theorem r191 {n : ℕ} (h : High n) (st : State n [67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16248703,1048573,524221,19423,223] 67108352) : False := by
  apply step h st 898184420 30 [58057,95189,2304167,10324411,15788303] [116916223,536866807,554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r192 h child
  · subst p; exact r214 h child
  · subst p; exact r217 h child
  · subst p; exact r218 h child

theorem r190 {n : ℕ} (h : High n) (st : State n [16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,1048573,524221,131071,19423,223] 16248704) : False := by
  apply step h st 489072462 29 [11593,14771,58057,95189,236297,357223,2313803,10324411,15788303,24403037] [67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r191 h child
  · subst p; exact r219 h child

theorem r189 {n : ℕ} (h : High n) (st : State n [8662657,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,1048573,524221,131071,126943] 8662658) : False := by
  exact heavy h st (by decide +kernel)

theorem r188 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,524221,126943,19423,223] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r187 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,131071,126943,19423,223] 1048574) : False := by
  apply step h st 169746217 28 [11593,14771,102287,178481,226013,236297,357223,429839,959603,2313803,10324411] [4194271,8662657,16248703,67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r188 h child
  · subst p; exact r189 h child
  · subst p; exact r190 h child
  · subst p; exact r221 h child
  · subst p; exact r223 h child

theorem r186 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,131071,126943,19423,223] 524288) : False := by
  apply step h st 15268124 24 [4813,61673,80659,102287,178481,226013,429839] [1048573,4194271,8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r187 h child
  · subst p; exact r224 h child
  · subst p; exact r236 h child

theorem r185 {n : ℕ} (h : High n) (st : State n [524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,131071,126943,19423,223] 524222) : False := by
  apply step h st 4737276 23 [4813,61673,80659,102287,226013] [524287,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r186 h child
  · subst p; exact r237 h child

theorem r184 {n : ℕ} (h : High n) (st : State n [262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,131071,126943,19423,223] 262112) : False := by
  apply step h st 2878956 22 [4813,23831,80659,161299,226013] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r185 h child
  · subst p; exact r238 h child

theorem r183 {n : ℕ} (h : High n) (st : State n [4194271,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,155383,126943,8191,223] 4194272) : False := by
  apply step h st 6986252 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r182 {n : ℕ} (h : High n) (st : State n [4194271,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048447,155383,126943,223] 4194272) : False := by
  apply step h st 13331495 24 [178481,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r181 {n : ℕ} (h : High n) (st : State n [16248703,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,2096893,155383,131071,223] 16248704) : False := by
  apply step h st 18663533 25 [236297] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r180 {n : ℕ} (h : High n) (st : State n [16248703,4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,2096893,155383,223] 16248704) : False := by
  apply step h st 27359485 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r179 {n : ℕ} (h : High n) (st : State n [4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2096893,155383,126943,223] 4194272) : False := by
  apply step h st 24422201 25 [178481,429839] [16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r180 h child

theorem r178 {n : ℕ} (h : High n) (st : State n [2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,155383,131071,126943,223] 2096894) : False := by
  apply step h st 17248404 25 [178481,236297,429839] [4194271,16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r179 h child
  · subst p; exact r181 h child

theorem r177 {n : ℕ} (h : High n) (st : State n [1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,131071,126943,223] 1048448) : False := by
  apply step h st 10864798 24 [13967,80659,178481,429839] [2096893,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r178 h child
  · subst p; exact r182 h child

theorem r176 {n : ℕ} (h : High n) (st : State n [16777183,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,155383,131071,126943,8191,223] 16777184) : False := by
  apply step h st 58097044 26 [959603] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r175 {n : ℕ} (h : High n) (st : State n [67108351,16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16777183,16248703,155383,8191,223] 67108352) : False := by
  apply step h st 80419536 27 [3013079] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r174 {n : ℕ} (h : High n) (st : State n [16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,155383,131071,8191,223] 16777184) : False := by
  apply step h st 74816032 27 [554551,3013079] [67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r175 h child

theorem r173 {n : ℕ} (h : High n) (st : State n [16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,524287,155383,131071,8191,223] 16248704) : False := by
  apply step h st 58508901 26 [10957,236297] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r174 h child

theorem r172 {n : ℕ} (h : High n) (st : State n [116916223,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,4194271,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 181751099 28 [586099] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r171 {n : ℕ} (h : High n) (st : State n [233803903,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,524287,155383,126943] 233803904) : False := by
  apply step h st 233803904 28 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r170 {n : ℕ} (h : High n) (st : State n [259979263,116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,33554167,524287,155383,8191] 259979264) : False := by
  apply step h st 294207086 29 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r169 {n : ℕ} (h : High n) (st : State n [116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 274772817 29 [] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r170 h child

theorem r168 {n : ℕ} (h : High n) (st : State n [33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,524287,155383,126943,8191,223] 33554168) : False := by
  apply step h st 239581729 28 [74471,554551,959603,3013079,3947549,17987077] [116916223,233803903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r169 h child
  · subst p; exact r171 h child

theorem r167 {n : ℕ} (h : High n) (st : State n [259979263,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,16777183,4194271,155383,8191,223] 259979264) : False := by
  apply step h st 482881948 29 [8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r166 {n : ℕ} (h : High n) (st : State n [259979263,233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,233803903,16777183,4194271,155383] 259979264) : False := by
  apply step h st 485145807 29 [8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r165 {n : ℕ} (h : High n) (st : State n [233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,16777183,4194271,155383,126943] 233803904) : False := by
  apply step h st 428085274 29 [8600659] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r166 h child

theorem r164 {n : ℕ} (h : High n) (st : State n [259979263,116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,16777183,4194271,155383,8191] 259979264) : False := by
  apply step h st 650902365 30 [2304167,8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r163 {n : ℕ} (h : High n) (st : State n [116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16777183,4194271,155383,126943,8191] 116916224) : False := by
  apply step h st 562830923 30 [586099,2304167,8600659] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r164 h child

theorem r162 {n : ℕ} (h : High n) (st : State n [2147483647,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,33554167,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 2681510492 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r161 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,33554167,16777183,126943,8191] 2147483648) : False := by
  apply step h st 2753508041 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r160 {n : ℕ} (h : High n) (st : State n [1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,33554167,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2230567167 32 [126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r161 h child

theorem r159 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 3113484092 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r158 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,16777183,126943,8191] 2147483648) : False := by
  apply step h st 3279065232 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r157 {n : ℕ} (h : High n) (st : State n [1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2619221019 32 [126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r158 h child

theorem r156 {n : ℕ} (h : High n) (st : State n [1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,16777183,155383,126943,8191,223] 1073733344) : False := by
  apply step h st 2561243364 32 [126322319,143896891] [1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r157 h child
  · subst p; exact r159 h child

theorem r155 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,259979263,33554167,16777183,8191,223] 5091590144) : False := by
  apply step h st 6742149674 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r154 {n : ℕ} (h : High n) (st : State n [2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,259979263,33554167,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 6280149212 33 [127807,228869,464773,287758651] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r155 h child

theorem r153 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,259979263,33554167,16777183,8191] 2147483648) : False := by
  apply step h st 8145359307 33 [127807,464773] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r152 {n : ℕ} (h : High n) (st : State n [1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,259979263,33554167,16777183,8191] 1108813088) : False := by
  apply step h st 5761388075 33 [127807,517243,126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r153 h child

theorem r151 {n : ℕ} (h : High n) (st : State n [5091590143,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 7259188891 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r150 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 10354100391 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r149 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,259979263,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 9303075558 34 [127807,228869,464773,287758651,505286279] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r150 h child

theorem r148 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,259979263,16777183,8191] 2147483648) : False := by
  apply step h st 15489185988 34 [127807,464773,505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r147 {n : ℕ} (h : High n) (st : State n [1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,259979263,16777183,8191] 1108813088) : False := by
  apply step h st 9341802994 34 [127807,517243,126322319,505286279] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r148 h child

theorem r146 {n : ℕ} (h : High n) (st : State n [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,259979263,16777183,155383,8191,223] 1073733344) : False := by
  apply step h st 6665263364 33 [127807,228869,517243,126322319,143896891,287758651] [1108813087,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r147 h child
  · subst p; exact r149 h child
  · subst p; exact r151 h child

theorem r145 {n : ℕ} (h : High n) (st : State n [259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,33554167,16777183,155383,8191,223] 259979264) : False := by
  apply step h st 4802158245 33 [127807,228869,517243,2304167,8600659,126322319,143896891,287758651] [1073733343,1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r146 h child
  · subst p; exact r152 h child
  · subst p; exact r154 h child

theorem r144 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 5680893175 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r143 {n : ℕ} (h : High n) (st : State n [4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 5261568536 33 [] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r144 h child

theorem r142 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,233803903,33554167,16777183,126943] 5091590144) : False := by
  apply step h st 7145588707 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r141 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,2147483647,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 8005043496 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r140 {n : ℕ} (h : High n) (st : State n [4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,2147483647,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 7288821596 33 [464773] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r141 h child

theorem r139 {n : ℕ} (h : High n) (st : State n [2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,233803903,33554167,16777183,155383,126943] 2147483648) : False := by
  apply step h st 6569368824 33 [464773] [4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r140 h child
  · subst p; exact r142 h child

theorem r138 {n : ℕ} (h : High n) (st : State n [5091590143,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,233803903,16777183,126943] 5091590144) : False := by
  apply step h st 7894105910 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r137 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,1073733343,233803903,16777183] 5091590144) : False := by
  apply step h st 9131995495 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r136 {n : ℕ} (h : High n) (st : State n [4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,1073733343,233803903,16777183,155383] 4159668224) : False := by
  apply step h st 8094948779 33 [] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r137 h child

end UnitaryResearch.ComponentTable
