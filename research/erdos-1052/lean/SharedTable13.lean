import SharedTable12

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r200 {n : ℕ} (h : High n) (st : State n [2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,636452863,536866807,116916223,16248703,524221] 2147477504) : False := by
  apply step h st 2986160792 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r201 h child

theorem r199 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,636452863,536866807,116916223,1048573,524221] 2147483648) : False := by
  apply step h st 3690608788 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r198 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,636452863,536866807,116916223,524221] 2147483648) : False := by
  apply step h st 4080169438 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r197 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,636452863,536866807,116916223,524221] 2147477504) : False := by
  apply step h st 3280542041 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r198 h child

theorem r196 {n : ℕ} (h : High n) (st : State n [2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,636452863,536866807,116916223,1048573,524221] 2079833984) : False := by
  apply step h st 2994625356 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r197 h child
  · subst p; exact r199 h child

theorem r195 {n : ℕ} (h : High n) (st : State n [636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,116916223,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2747388130 32 [24967549,37025297,55019399] [2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r196 h child
  · subst p; exact r200 h child
  · subst p; exact r202 h child

theorem r194 {n : ℕ} (h : High n) (st : State n [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,116916223,16248703,1048573,524221,19423] 536866808) : False := by
  apply step h st 2163647104 32 [2304167,24967549,37025297,55019399] [636452863,2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r195 h child
  · subst p; exact r203 h child
  · subst p; exact r207 h child
  · subst p; exact r209 h child

theorem r193 {n : ℕ} (h : High n) (st : State n [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,16248703,1048573,524221,19423] 116916224) : False := by
  apply step h st 1728313323 31 [58057,2304167,10324411,15788303,24967549,55019399] [536866807,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r194 h child
  · subst p; exact r210 h child

theorem r192 {n : ℕ} (h : High n) (st : State n [67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16248703,1048573,524221,19423,223] 67108352) : False := by
  apply step h st 898335709 30 [58057,95189,2304167,10324411,15788303] [116916223,536866807,554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r193 h child
  · subst p; exact r215 h child
  · subst p; exact r218 h child
  · subst p; exact r219 h child

theorem r191 {n : ℕ} (h : High n) (st : State n [16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,1048573,524221,131071,19423,223] 16248704) : False := by
  apply step h st 489117315 29 [11593,14771,58057,95189,236297,357223,2313803,10324411,15788303,24403037] [67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r192 h child
  · subst p; exact r220 h child

theorem r190 {n : ℕ} (h : High n) (st : State n [8662657,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,1048573,524221,131071,126943] 8662658) : False := by
  exact heavy h st (by decide +kernel)

theorem r189 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,524221,126943,19423,223] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r188 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,131071,126943,19423,223] 1048574) : False := by
  apply step h st 169751620 28 [11593,14771,102287,178481,226013,236297,357223,429839,959603,2313803,10324411] [4194271,8662657,16248703,67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r189 h child
  · subst p; exact r190 h child
  · subst p; exact r191 h child
  · subst p; exact r222 h child
  · subst p; exact r224 h child

theorem r187 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,131071,126943,19423,223] 524288) : False := by
  apply step h st 15268168 24 [4813,61673,80659,102287,178481,226013,429839] [1048573,4194271,8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r188 h child
  · subst p; exact r225 h child
  · subst p; exact r237 h child

theorem r186 {n : ℕ} (h : High n) (st : State n [524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,131071,126943,19423,223] 524222) : False := by
  apply step h st 4737281 23 [4813,61673,80659,102287,226013] [524287,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r187 h child
  · subst p; exact r238 h child

theorem r185 {n : ℕ} (h : High n) (st : State n [262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,131071,126943,19423,223] 262112) : False := by
  apply step h st 2878957 22 [4813,23831,80659,161299,226013] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r186 h child
  · subst p; exact r239 h child

theorem r184 {n : ℕ} (h : High n) (st : State n [4194271,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,155383,126943,8191,223] 4194272) : False := by
  apply step h st 6986262 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r183 {n : ℕ} (h : High n) (st : State n [4194271,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048447,155383,126943,223] 4194272) : False := by
  apply step h st 13331533 24 [178481,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r182 {n : ℕ} (h : High n) (st : State n [16248703,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,2096893,155383,131071,223] 16248704) : False := by
  apply step h st 18663607 25 [236297] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r181 {n : ℕ} (h : High n) (st : State n [16248703,4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,2096893,155383,223] 16248704) : False := by
  apply step h st 27359646 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r180 {n : ℕ} (h : High n) (st : State n [4194271,2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,2096893,155383,126943,223] 4194272) : False := by
  apply step h st 24422329 25 [178481,429839] [16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r181 h child

theorem r179 {n : ℕ} (h : High n) (st : State n [2096893,1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,155383,131071,126943,223] 2096894) : False := by
  apply step h st 17248467 25 [178481,236297,429839] [4194271,16248703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r180 h child
  · subst p; exact r182 h child

theorem r178 {n : ℕ} (h : High n) (st : State n [1048447,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,131071,126943,223] 1048448) : False := by
  apply step h st 10864823 24 [13967,80659,178481,429839] [2096893,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r179 h child
  · subst p; exact r183 h child

theorem r177 {n : ℕ} (h : High n) (st : State n [16777183,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,155383,131071,126943,8191,223] 16777184) : False := by
  apply step h st 58097677 26 [959603] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r176 {n : ℕ} (h : High n) (st : State n [67108351,16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16777183,16248703,155383,8191,223] 67108352) : False := by
  apply step h st 80420749 27 [3013079] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r175 {n : ℕ} (h : High n) (st : State n [16777183,16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,155383,131071,8191,223] 16777184) : False := by
  apply step h st 74817082 27 [554551,3013079] [67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r176 h child

theorem r174 {n : ℕ} (h : High n) (st : State n [16248703,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,524287,155383,131071,8191,223] 16248704) : False := by
  apply step h st 58509543 26 [10957,236297] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r175 h child

theorem r173 {n : ℕ} (h : High n) (st : State n [116916223,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,4194271,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 181757293 28 [586099] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r172 {n : ℕ} (h : High n) (st : State n [233803903,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,524287,155383,126943] 233803904) : False := by
  apply step h st 233803904 28 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r171 {n : ℕ} (h : High n) (st : State n [259979263,116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,33554167,524287,155383,8191] 259979264) : False := by
  apply step h st 294223316 29 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r170 {n : ℕ} (h : High n) (st : State n [116916223,33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,524287,155383,126943,8191] 116916224) : False := by
  apply step h st 274786974 29 [] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r171 h child

theorem r169 {n : ℕ} (h : High n) (st : State n [33554167,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,524287,155383,126943,8191,223] 33554168) : False := by
  apply step h st 239592492 28 [74471,554551,959603,3013079,3947549,17987077] [116916223,233803903]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r170 h child
  · subst p; exact r172 h child

theorem r168 {n : ℕ} (h : High n) (st : State n [259979263,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,16777183,4194271,155383,8191,223] 259979264) : False := by
  apply step h st 482925673 29 [8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r167 {n : ℕ} (h : High n) (st : State n [259979263,233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,233803903,16777183,4194271,155383] 259979264) : False := by
  apply step h st 485196248 29 [8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r166 {n : ℕ} (h : High n) (st : State n [233803903,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,16777183,4194271,155383,126943] 233803904) : False := by
  apply step h st 428124547 29 [8600659] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r167 h child

theorem r165 {n : ℕ} (h : High n) (st : State n [259979263,116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,16777183,4194271,155383,8191] 259979264) : False := by
  apply step h st 650981813 30 [2304167,8600659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r164 {n : ℕ} (h : High n) (st : State n [116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16777183,4194271,155383,126943,8191] 116916224) : False := by
  apply step h st 562890325 30 [586099,2304167,8600659] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r165 h child

theorem r163 {n : ℕ} (h : High n) (st : State n [2147483647,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,33554167,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 2682709444 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r162 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,33554167,16777183,126943,8191] 2147483648) : False := by
  apply step h st 2754930364 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r161 {n : ℕ} (h : High n) (st : State n [1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,33554167,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2231633840 32 [126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r162 h child

theorem r160 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 3115100562 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r159 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,16777183,126943,8191] 2147483648) : False := by
  apply step h st 3281082522 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r158 {n : ℕ} (h : High n) (st : State n [1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2620691913 32 [126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r159 h child

theorem r157 {n : ℕ} (h : High n) (st : State n [1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,16777183,155383,126943,8191,223] 1073733344) : False := by
  apply step h st 2562473949 32 [126322319,143896891] [1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r158 h child
  · subst p; exact r160 h child

theorem r156 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,259979263,33554167,16777183,8191,223] 5091590144) : False := by
  apply step h st 6749734294 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r155 {n : ℕ} (h : High n) (st : State n [2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,259979263,33554167,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 6286729479 33 [127807,228869,464773,287758651] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r156 h child

theorem r154 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,259979263,33554167,16777183,8191] 2147483648) : False := by
  apply step h st 8157818375 33 [127807,464773] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r153 {n : ℕ} (h : High n) (st : State n [1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,259979263,33554167,16777183,8191] 1108813088) : False := by
  apply step h st 5768509780 33 [127807,517243,126322319] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r154 h child

theorem r152 {n : ℕ} (h : High n) (st : State n [5091590143,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 7269082825 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r151 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 10371999178 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r150 {n : ℕ} (h : High n) (st : State n [2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,259979263,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 9317522494 34 [127807,228869,464773,287758651,505286279] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r151 h child

theorem r149 {n : ℕ} (h : High n) (st : State n [2147483647,1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,259979263,16777183,8191] 2147483648) : False := by
  apply step h st 15534301053 34 [127807,464773,505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r148 {n : ℕ} (h : High n) (st : State n [1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,259979263,16777183,8191] 1108813088) : False := by
  apply step h st 9360541065 34 [127807,517243,126322319,505286279] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r149 h child

theorem r147 {n : ℕ} (h : High n) (st : State n [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,259979263,16777183,155383,8191,223] 1073733344) : False := by
  apply step h st 6673603613 33 [127807,228869,517243,126322319,143896891,287758651] [1108813087,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r148 h child
  · subst p; exact r150 h child
  · subst p; exact r152 h child

theorem r146 {n : ℕ} (h : High n) (st : State n [259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,33554167,16777183,155383,8191,223] 259979264) : False := by
  apply step h st 4806486028 33 [127807,228869,517243,2304167,8600659,126322319,143896891,287758651] [1073733343,1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r147 h child
  · subst p; exact r153 h child
  · subst p; exact r155 h child

theorem r145 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 5687817149 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r144 {n : ℕ} (h : High n) (st : State n [4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 5267507540 33 [] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r145 h child

theorem r143 {n : ℕ} (h : High n) (st : State n [5091590143,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,233803903,33554167,16777183,126943] 5091590144) : False := by
  apply step h st 7155175196 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r142 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,2147483647,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 8017076693 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r141 {n : ℕ} (h : High n) (st : State n [4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,2147483647,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 7298796526 33 [464773] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r142 h child

theorem r140 {n : ℕ} (h : High n) (st : State n [2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,233803903,33554167,16777183,155383,126943] 2147483648) : False := by
  apply step h st 6577470667 33 [464773] [4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r141 h child
  · subst p; exact r143 h child

theorem r139 {n : ℕ} (h : High n) (st : State n [5091590143,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,233803903,16777183,126943] 5091590144) : False := by
  apply step h st 7907482161 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r138 {n : ℕ} (h : High n) (st : State n [5091590143,4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,1073733343,233803903,16777183] 5091590144) : False := by
  apply step h st 9149900535 34 [505286279] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r137 {n : ℕ} (h : High n) (st : State n [4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,1073733343,233803903,16777183,155383] 4159668224) : False := by
  apply step h st 8109014935 33 [] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r138 h child

end UnitaryResearch.SharedTable
