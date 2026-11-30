import SharedTable11

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r264 {n : ℕ} (h : High n) (st : State n [262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,126943,19423,223] 262112) : False := by
  apply step h st 960593 20 [] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r265 h child
  · subst p; exact r268 h child

theorem r263 {n : ℕ} (h : High n) (st : State n [1048447,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,126943,223] 1048448) : False := by
  apply step h st 1345596 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r262 {n : ℕ} (h : High n) (st : State n [1048573,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,126943,8191,223] 1048574) : False := by
  apply step h st 1996934 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r261 {n : ℕ} (h : High n) (st : State n [2096893,1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,155383,126943,223] 2096894) : False := by
  apply step h st 2508933 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r260 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,155383,126943,223] 1048574) : False := by
  apply step h st 2311392 22 [13967] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r261 h child

theorem r259 {n : ℕ} (h : High n) (st : State n [1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,126943,223] 1048448) : False := by
  apply step h st 1996967 21 [13967] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r260 h child

theorem r258 {n : ℕ} (h : High n) (st : State n [524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,126943,8191,223] 524288) : False := by
  apply step h st 1757817 21 [4813,13967] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r259 h child
  · subst p; exact r262 h child

theorem r257 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,126943,223] 1048574) : False := by
  apply step h st 4381052 23 [13967,161299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r256 {n : ℕ} (h : High n) (st : State n [524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,126943,223] 524288) : False := by
  apply step h st 3374099 22 [4813,13967,161299] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r257 h child

theorem r255 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,126943,223] 1048574) : False := by
  apply step h st 10869657 24 [13967,102287,178481,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r254 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,126943,223] 524288) : False := by
  apply step h st 6245356 23 [4813,13967,61673,102287] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r255 h child

theorem r253 {n : ℕ} (h : High n) (st : State n [524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,126943,223] 524222) : False := by
  apply step h st 2892253 22 [4813,13967,61673] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r254 h child

theorem r252 {n : ℕ} (h : High n) (st : State n [262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,126943,223] 262112) : False := by
  apply step h st 1981308 21 [4813,13967] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r253 h child
  · subst p; exact r256 h child

theorem r251 {n : ℕ} (h : High n) (st : State n [155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [155383,126943,8191,223] 155384) : False := by
  apply step h st 1215587 21 [4813] [262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r252 h child
  · subst p; exact r258 h child
  · subst p; exact r263 h child

theorem r250 {n : ℕ} (h : High n) (st : State n [1048447,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,131071,126943,19423,223] 1048448) : False := by
  apply step h st 1812474 21 [80659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r249 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,131071,126943,19423,8191,223] 1048574) : False := by
  apply step h st 2750552 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r248 {n : ℕ} (h : High n) (st : State n [2096893,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,524287,131071,126943,19423,223] 2096894) : False := by
  apply step h st 2996252 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r247 {n : ℕ} (h : High n) (st : State n [2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,131071,126943,19423,223] 2096894) : False := by
  apply step h st 3647698 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r246 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,131071,126943,19423,223] 1048574) : False := by
  apply step h st 3289999 22 [226013] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r247 h child

theorem r245 {n : ℕ} (h : High n) (st : State n [1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,131071,126943,19423,223] 1048448) : False := by
  apply step h st 2750606 22 [80659,226013] [1048573,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r246 h child
  · subst p; exact r248 h child

theorem r244 {n : ℕ} (h : High n) (st : State n [524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,131071,126943,19423,8191,223] 524288) : False := by
  apply step h st 2363127 22 [4813,80659] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r245 h child
  · subst p; exact r249 h child

theorem r243 {n : ℕ} (h : High n) (st : State n [4194271,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,262111,126943,19423,223] 4194272) : False := by
  apply step h st 5888627 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r242 {n : ℕ} (h : High n) (st : State n [8662657,4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,1048573,262111,126943] 8662658) : False := by
  apply step h st 8662658 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r241 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,262111,126943,19423,223] 4194272) : False := by
  apply step h st 9073250 24 [61223,178481,429839] [8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r242 h child

theorem r240 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,131071,126943,19423,223] 1048574) : False := by
  apply step h st 7992624 23 [161299,226013,429839] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r241 h child

theorem r239 {n : ℕ} (h : High n) (st : State n [524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,131071,126943,19423,223] 524288) : False := by
  apply step h st 5413595 23 [4813,80659,161299,226013] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r240 h child
  · subst p; exact r243 h child

theorem r238 {n : ℕ} (h : High n) (st : State n [4194271,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524221,126943,19423,223] 4194272) : False := by
  apply step h st 5153005 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r237 {n : ℕ} (h : High n) (st : State n [8662657,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,524287,524221,131071,126943] 8662658) : False := by
  apply step h st 15013503 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r236 {n : ℕ} (h : High n) (st : State n [16777183,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,4194271,524221,126943,19423,223] 16777184) : False := by
  apply step h st 21335986 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r235 {n : ℕ} (h : High n) (st : State n [16777183,16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,4194271,524221,19423,223] 16777184) : False := by
  apply step h st 23243538 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r234 {n : ℕ} (h : High n) (st : State n [16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,524287,524221,19423,223] 16248704) : False := by
  apply step h st 21391286 25 [11593] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r235 h child

theorem r233 {n : ℕ} (h : High n) (st : State n [17325313,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,4194271,524287,524221,126943] 17325314) : False := by
  apply step h st 22000317 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r232 {n : ℕ} (h : High n) (st : State n [17325313,16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,4194271,524221,126943] 17325314) : False := by
  apply step h st 24273961 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r231 {n : ℕ} (h : High n) (st : State n [16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,8662657,4194271,524221,126943] 16777184) : False := by
  apply step h st 22065705 25 [] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r232 h child

theorem r230 {n : ℕ} (h : High n) (st : State n [17325313,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16248703,4194271,524287,524221] 17325314) : False := by
  apply step h st 24355827 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r229 {n : ℕ} (h : High n) (st : State n [17325313,16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,16248703,4194271,524221] 17325314) : False := by
  apply step h st 27173578 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r228 {n : ℕ} (h : High n) (st : State n [16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,8662657,4194271,524221] 16777184) : False := by
  apply step h st 24435993 25 [] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r229 h child

theorem r227 {n : ℕ} (h : High n) (st : State n [16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,8662657,4194271,524287,524221] 16248704) : False := by
  apply step h st 22133334 25 [11593] [16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r228 h child
  · subst p; exact r230 h child

theorem r226 {n : ℕ} (h : High n) (st : State n [8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,524287,524221,126943] 8662658) : False := by
  apply step h st 20170775 25 [11593] [16248703,16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r227 h child
  · subst p; exact r231 h child
  · subst p; exact r233 h child

theorem r225 {n : ℕ} (h : High n) (st : State n [4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,524221,126943,19423,223] 4194272) : False := by
  apply step h st 19765007 25 [11593,178481,429839] [8662657,16248703,16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r226 h child
  · subst p; exact r234 h child
  · subst p; exact r236 h child

theorem r224 {n : ℕ} (h : High n) (st : State n [116916223,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,1048573,524221,131071,126943,19423] 116916224) : False := by
  apply step h st 186692931 28 [10324411] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r223 {n : ℕ} (h : High n) (st : State n [116916223,67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,1048573,524221,126943,19423] 116916224) : False := by
  apply step h st 225985661 28 [10324411] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r222 {n : ℕ} (h : High n) (st : State n [67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,1048573,524221,126943,19423,223] 67108352) : False := by
  apply step h st 201627931 28 [10324411] [116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r223 h child

theorem r221 {n : ℕ} (h : High n) (st : State n [636452863,116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,16248703,1048573,524221,131071] 636452864) : False := by
  apply step h st 708351770 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r220 {n : ℕ} (h : High n) (st : State n [116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16248703,1048573,524221,131071,19423] 116916224) : False := by
  apply step h st 662283025 30 [58057,2304167,10324411,15788303,24403037] [636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r221 h child

theorem r219 {n : ℕ} (h : High n) (st : State n [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,67108351,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 985251687 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r218 {n : ℕ} (h : High n) (st : State n [554410111,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,67108351,16248703,1048573,524221] 554410112) : False := by
  apply step h st 874617646 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r217 {n : ℕ} (h : High n) (st : State n [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 1112900569 31 [24967549,37025297] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r216 {n : ℕ} (h : High n) (st : State n [554410111,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,536866807,16248703,1048573,524221] 554410112) : False := by
  apply step h st 989795542 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r215 {n : ℕ} (h : High n) (st : State n [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,16248703,1048573,524221,19423,223] 536866808) : False := by
  apply step h st 1003257188 30 [2304167] [554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r216 h child
  · subst p; exact r217 h child

theorem r214 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,636452863,116916223,67108351,1048573,524221] 2147483648) : False := by
  apply step h st 2670661380 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r213 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,636452863,116916223,67108351,524221] 2147483648) : False := by
  apply step h st 2868872956 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r212 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,636452863,116916223,67108351,524221] 2147477504) : False := by
  apply step h st 2373921696 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r213 h child

theorem r211 {n : ℕ} (h : High n) (st : State n [2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,636452863,116916223,67108351,1048573,524221] 2079833984) : False := by
  apply step h st 2220506020 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r212 h child
  · subst p; exact r214 h child

theorem r210 {n : ℕ} (h : High n) (st : State n [636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,67108351,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2081606142 31 [24967549,55019399] [2079833983]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r211 h child

theorem r209 {n : ℕ} (h : High n) (st : State n [2147483647,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,536866807,116916223,16248703,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2597679987 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r208 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,536866807,116916223,16248703,524221,19423] 2147483648) : False := by
  apply step h st 2784826927 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r207 {n : ℕ} (h : High n) (st : State n [2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,536866807,116916223,16248703,524221,19423] 2147477504) : False := by
  apply step h st 2309049322 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r208 h child

theorem r206 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,536866807,116916223,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2791367437 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r205 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,536866807,116916223,524221,19423] 2147483648) : False := by
  apply step h st 3008629872 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r204 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,536866807,116916223,524221,19423] 2147477504) : False := by
  apply step h st 2481216012 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r205 h child

theorem r203 {n : ℕ} (h : High n) (st : State n [2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,536866807,116916223,1048573,524221,19423] 2079833984) : False := by
  apply step h st 2314107168 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r204 h child
  · subst p; exact r206 h child

theorem r202 {n : ℕ} (h : High n) (st : State n [2147483647,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,636452863,536866807,116916223,16248703,1048573,524221] 2147483648) : False := by
  apply step h st 3359430055 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r201 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,636452863,536866807,116916223,16248703,524221] 2147483648) : False := by
  apply step h st 3679184058 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SharedTable
