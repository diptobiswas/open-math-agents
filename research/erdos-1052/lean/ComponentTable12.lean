import ComponentTable11

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r263 {n : ℕ} (h : High n) (st : State n [262111,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,126943,19423,223] 262112) : False := by
  apply step h st 960593 20 [] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r264 h child
  · subst p; exact r267 h child

theorem r262 {n : ℕ} (h : High n) (st : State n [1048447,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,155383,126943,223] 1048448) : False := by
  apply step h st 1345596 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r261 {n : ℕ} (h : High n) (st : State n [1048573,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,155383,126943,8191,223] 1048574) : False := by
  apply step h st 1996933 21 [13967] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r260 {n : ℕ} (h : High n) (st : State n [2096893,1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,155383,126943,223] 2096894) : False := by
  apply step h st 2508932 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r259 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,155383,126943,223] 1048574) : False := by
  apply step h st 2311391 22 [13967] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r260 h child

theorem r258 {n : ℕ} (h : High n) (st : State n [1048447,524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,155383,126943,223] 1048448) : False := by
  apply step h st 1996966 21 [13967] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r259 h child

theorem r257 {n : ℕ} (h : High n) (st : State n [524287,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,155383,126943,8191,223] 524288) : False := by
  apply step h st 1757817 21 [4813,13967] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r258 h child
  · subst p; exact r261 h child

theorem r256 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,155383,126943,223] 1048574) : False := by
  apply step h st 4381048 23 [13967,161299] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r255 {n : ℕ} (h : High n) (st : State n [524287,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,155383,126943,223] 524288) : False := by
  apply step h st 3374097 22 [4813,13967,161299] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r256 h child

theorem r254 {n : ℕ} (h : High n) (st : State n [1048573,524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,524221,155383,126943,223] 1048574) : False := by
  apply step h st 10869632 24 [13967,102287,178481,429839] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r253 {n : ℕ} (h : High n) (st : State n [524287,524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,524221,155383,126943,223] 524288) : False := by
  apply step h st 6245348 23 [4813,13967,61673,102287] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r254 h child

theorem r252 {n : ℕ} (h : High n) (st : State n [524221,262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [524221,155383,126943,223] 524222) : False := by
  apply step h st 2892251 22 [4813,13967,61673] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r253 h child

theorem r251 {n : ℕ} (h : High n) (st : State n [262111,155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [262111,155383,126943,223] 262112) : False := by
  apply step h st 1981307 21 [4813,13967] [524221,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r252 h child
  · subst p; exact r255 h child

theorem r250 {n : ℕ} (h : High n) (st : State n [155383,126943,19423,8191,3967,607,223,31,19,7,5,3] [155383,126943,8191,223] 155384) : False := by
  apply step h st 1215587 21 [4813] [262111,524287,1048447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r251 h child
  · subst p; exact r257 h child
  · subst p; exact r262 h child

theorem r249 {n : ℕ} (h : High n) (st : State n [1048447,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,131071,126943,19423,223] 1048448) : False := by
  apply step h st 1812473 21 [80659] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r248 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,131071,126943,19423,8191,223] 1048574) : False := by
  apply step h st 2750550 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r247 {n : ℕ} (h : High n) (st : State n [2096893,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,524287,131071,126943,19423,223] 2096894) : False := by
  apply step h st 2996251 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r246 {n : ℕ} (h : High n) (st : State n [2096893,1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2096893,1048573,131071,126943,19423,223] 2096894) : False := by
  apply step h st 3647695 22 [226013] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r245 {n : ℕ} (h : High n) (st : State n [1048573,1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,1048447,131071,126943,19423,223] 1048574) : False := by
  apply step h st 3289997 22 [226013] [2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r246 h child

theorem r244 {n : ℕ} (h : High n) (st : State n [1048447,524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048447,524287,131071,126943,19423,223] 1048448) : False := by
  apply step h st 2750605 22 [80659,226013] [1048573,2096893]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r245 h child
  · subst p; exact r247 h child

theorem r243 {n : ℕ} (h : High n) (st : State n [524287,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,131071,126943,19423,8191,223] 524288) : False := by
  apply step h st 2363126 22 [4813,80659] [1048447,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r244 h child
  · subst p; exact r248 h child

theorem r242 {n : ℕ} (h : High n) (st : State n [4194271,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,262111,126943,19423,223] 4194272) : False := by
  apply step h st 5888621 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r241 {n : ℕ} (h : High n) (st : State n [8662657,4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,1048573,262111,126943] 8662658) : False := by
  apply step h st 8662658 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r240 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,262111,126943,19423,223] 4194272) : False := by
  apply step h st 9073235 24 [61223,178481,429839] [8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r241 h child

theorem r239 {n : ℕ} (h : High n) (st : State n [1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,131071,126943,19423,223] 1048574) : False := by
  apply step h st 7992612 23 [161299,226013,429839] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r240 h child

theorem r238 {n : ℕ} (h : High n) (st : State n [524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,131071,126943,19423,223] 524288) : False := by
  apply step h st 5413590 23 [4813,80659,161299,226013] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r239 h child
  · subst p; exact r242 h child

theorem r237 {n : ℕ} (h : High n) (st : State n [4194271,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524221,126943,19423,223] 4194272) : False := by
  apply step h st 5152999 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r236 {n : ℕ} (h : High n) (st : State n [8662657,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,524287,524221,131071,126943] 8662658) : False := by
  apply step h st 15013455 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r235 {n : ℕ} (h : High n) (st : State n [16777183,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,4194271,524221,126943,19423,223] 16777184) : False := by
  apply step h st 21335901 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r234 {n : ℕ} (h : High n) (st : State n [16777183,16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,4194271,524221,19423,223] 16777184) : False := by
  apply step h st 23243436 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r233 {n : ℕ} (h : High n) (st : State n [16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,524287,524221,19423,223] 16248704) : False := by
  apply step h st 21391200 25 [11593] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r234 h child

theorem r232 {n : ℕ} (h : High n) (st : State n [17325313,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,4194271,524287,524221,126943] 17325314) : False := by
  apply step h st 22000213 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r231 {n : ℕ} (h : High n) (st : State n [17325313,16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,4194271,524221,126943] 17325314) : False := by
  apply step h st 24273835 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r230 {n : ℕ} (h : High n) (st : State n [16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,8662657,4194271,524221,126943] 16777184) : False := by
  apply step h st 22065601 25 [] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r231 h child

theorem r229 {n : ℕ} (h : High n) (st : State n [17325313,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16248703,4194271,524287,524221] 17325314) : False := by
  apply step h st 24355700 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r228 {n : ℕ} (h : High n) (st : State n [17325313,16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,16248703,4194271,524221] 17325314) : False := by
  apply step h st 27173420 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r227 {n : ℕ} (h : High n) (st : State n [16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,8662657,4194271,524221] 16777184) : False := by
  apply step h st 24435865 25 [] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r228 h child

theorem r226 {n : ℕ} (h : High n) (st : State n [16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,8662657,4194271,524287,524221] 16248704) : False := by
  apply step h st 22133229 25 [11593] [16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r227 h child
  · subst p; exact r229 h child

theorem r225 {n : ℕ} (h : High n) (st : State n [8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,524287,524221,126943] 8662658) : False := by
  apply step h st 20170688 25 [11593] [16248703,16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r226 h child
  · subst p; exact r230 h child
  · subst p; exact r232 h child

theorem r224 {n : ℕ} (h : High n) (st : State n [4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,524221,126943,19423,223] 4194272) : False := by
  apply step h st 19764933 25 [11593,178481,429839] [8662657,16248703,16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r225 h child
  · subst p; exact r233 h child
  · subst p; exact r235 h child

theorem r223 {n : ℕ} (h : High n) (st : State n [116916223,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,1048573,524221,131071,126943,19423] 116916224) : False := by
  apply step h st 186686396 28 [10324411] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r222 {n : ℕ} (h : High n) (st : State n [116916223,67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,1048573,524221,126943,19423] 116916224) : False := by
  apply step h st 225976086 28 [10324411] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r221 {n : ℕ} (h : High n) (st : State n [67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,1048573,524221,126943,19423,223] 67108352) : False := by
  apply step h st 201620309 28 [10324411] [116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r222 h child

theorem r220 {n : ℕ} (h : High n) (st : State n [636452863,116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,16248703,1048573,524221,131071] 636452864) : False := by
  apply step h st 708257702 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r219 {n : ℕ} (h : High n) (st : State n [116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16248703,1048573,524221,131071,19423] 116916224) : False := by
  apply step h st 662200795 30 [58057,2304167,10324411,15788303,24403037] [636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r220 h child

theorem r218 {n : ℕ} (h : High n) (st : State n [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,67108351,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 985069710 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r217 {n : ℕ} (h : High n) (st : State n [554410111,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,67108351,16248703,1048573,524221] 554410112) : False := by
  apply step h st 874453758 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r216 {n : ℕ} (h : High n) (st : State n [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 1112668389 31 [24967549,37025297] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r215 {n : ℕ} (h : High n) (st : State n [554410111,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,536866807,16248703,1048573,524221] 554410112) : False := by
  apply step h st 989585652 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r214 {n : ℕ} (h : High n) (st : State n [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,16248703,1048573,524221,19423,223] 536866808) : False := by
  apply step h st 1003068500 30 [2304167] [554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r215 h child
  · subst p; exact r216 h child

theorem r213 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,636452863,116916223,67108351,1048573,524221] 2147483648) : False := by
  apply step h st 2669473170 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r212 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,636452863,116916223,67108351,524221] 2147483648) : False := by
  apply step h st 2867501873 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r211 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,636452863,116916223,67108351,524221] 2147477504) : False := by
  apply step h st 2372865509 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r212 h child

theorem r210 {n : ℕ} (h : High n) (st : State n [2079833983,636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,636452863,116916223,67108351,1048573,524221] 2079833984) : False := by
  apply step h st 2219581908 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r211 h child
  · subst p; exact r213 h child

theorem r209 {n : ℕ} (h : High n) (st : State n [636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,67108351,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2080794006 31 [24967549,55019399] [2079833983]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r210 h child

theorem r208 {n : ℕ} (h : High n) (st : State n [2147483647,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,536866807,116916223,16248703,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2596555817 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r207 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,536866807,116916223,16248703,524221,19423] 2147483648) : False := by
  apply step h st 2783534983 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r206 {n : ℕ} (h : High n) (st : State n [2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,536866807,116916223,16248703,524221,19423] 2147477504) : False := by
  apply step h st 2308050059 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r207 h child

theorem r205 {n : ℕ} (h : High n) (st : State n [2147483647,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,536866807,116916223,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2790069419 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r204 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,536866807,116916223,524221,19423] 2147483648) : False := by
  apply step h st 3007121986 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r203 {n : ℕ} (h : High n) (st : State n [2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,536866807,116916223,524221,19423] 2147477504) : False := by
  apply step h st 2480062218 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r204 h child

theorem r202 {n : ℕ} (h : High n) (st : State n [2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,536866807,116916223,1048573,524221,19423] 2079833984) : False := by
  apply step h st 2313103523 32 [] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r203 h child
  · subst p; exact r205 h child

theorem r201 {n : ℕ} (h : High n) (st : State n [2147483647,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,636452863,536866807,116916223,16248703,1048573,524221] 2147483648) : False := by
  apply step h st 3357550146 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r200 {n : ℕ} (h : High n) (st : State n [2147483647,2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,636452863,536866807,116916223,16248703,524221] 2147483648) : False := by
  apply step h st 3676929375 32 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.ComponentTable
