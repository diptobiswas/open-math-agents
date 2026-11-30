import ComponentTable08

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r455 {n : ℕ} (h : High n) (st : State n [7855711,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,1048573,228223,131071,157] 7855712) : False := by
  apply step h st 28612920 25 [8753,178481,236297] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r454 {n : ℕ} (h : High n) (st : State n [38845567,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [38845567,4194271,1048573,228223,127] 38845568) : False := by
  apply step h st 39725103 26 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r453 {n : ℕ} (h : High n) (st : State n [38845567,33554167,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [38845567,33554167,1048573,228223,127] 38845568) : False := by
  apply step h st 43394782 26 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r452 {n : ℕ} (h : High n) (st : State n [33554167,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33554167,1048573,228223,1933,157,127] 33554168) : False := by
  apply step h st 45929182 26 [2402063] [38845567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r453 h child

theorem r451 {n : ℕ} (h : High n) (st : State n [38845567,29212543,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [38845567,29212543,4194271,1048573,127] 38845568) : False := by
  apply step h st 43998852 26 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r450 {n : ℕ} (h : High n) (st : State n [38845567,33554167,29212543,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [38845567,33554167,29212543,1048573,127] 38845568) : False := by
  apply step h st 48545782 26 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r449 {n : ℕ} (h : High n) (st : State n [33554167,29212543,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33554167,29212543,1048573,1933,157,127] 33554168) : False := by
  apply step h st 50934241 26 [2402063] [38845567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r450 h child

theorem r448 {n : ℕ} (h : High n) (st : State n [29212543,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [29212543,4194271,1048573,1933,157,127] 29212544) : False := by
  apply step h st 46520677 26 [288283,2402063] [33554167,38845567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r449 h child
  · subst p; exact r451 h child

theorem r447 {n : ℕ} (h : High n) (st : State n [33554167,7855711,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33554167,7855711,1048573,228223,157] 33554168) : False := by
  apply step h st 63329365 26 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r446 {n : ℕ} (h : High n) (st : State n [33554167,29212543,7855711,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33554167,29212543,7855711,1048573,157] 33554168) : False := by
  apply step h st 74932582 27 [3947549] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r445 {n : ℕ} (h : High n) (st : State n [29212543,7855711,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [29212543,7855711,4194271,1048573,157] 29212544) : False := by
  apply step h st 64624182 26 [] [33554167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r446 h child

theorem r444 {n : ℕ} (h : High n) (st : State n [7855711,4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,4194271,1048573,228223,157] 7855712) : False := by
  apply step h st 55806009 26 [8753,178481] [29212543,33554167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r445 h child
  · subst p; exact r447 h child

theorem r443 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1048573,228223,1933,157,127] 4194272) : False := by
  apply step h st 42309579 26 [6449,8753,147311,178481,288283,2402063] [7855711,29212543,33554167,38845567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r444 h child
  · subst p; exact r448 h child
  · subst p; exact r452 h child
  · subst p; exact r454 h child

theorem r442 {n : ℕ} (h : High n) (st : State n [67108351,29212543,2552191,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [67108351,29212543,2552191,1048573,1933] 67108352) : False := by
  apply step h st 79712074 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r441 {n : ℕ} (h : High n) (st : State n [29212543,2552191,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [29212543,2552191,1048573,131071,1933] 29212544) : False := by
  apply step h st 73477936 27 [] [67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r442 h child

theorem r440 {n : ℕ} (h : High n) (st : State n [4194271,2552191,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2552191,1048573,228223,1933] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r439 {n : ℕ} (h : High n) (st : State n [2552191,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,1048573,228223,131071,1933] 2552192) : False := by
  apply step h st 62287207 26 [28201,178481,208357,236297,1570579] [4194271,29212543]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r440 h child
  · subst p; exact r441 h child

theorem r438 {n : ℕ} (h : High n) (st : State n [67108351,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [67108351,2427847,1048573,228223,127] 67108352) : False := by
  apply step h st 73763166 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r437 {n : ℕ} (h : High n) (st : State n [33292033,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33292033,2427847,1048573,228223] 33292034) : False := by
  apply step h st 68704643 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r436 {n : ℕ} (h : High n) (st : State n [67108351,29212543,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [67108351,29212543,2427847,1048573,127] 67108352) : False := by
  apply step h st 89994677 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r435 {n : ℕ} (h : High n) (st : State n [33292033,29212543,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [33292033,29212543,2427847,1048573] 33292034) : False := by
  apply step h st 85452547 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r434 {n : ℕ} (h : High n) (st : State n [29212543,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [29212543,2427847,1048573,131071,127] 29212544) : False := by
  apply step h st 82127799 27 [] [33292033,67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r435 h child
  · subst p; exact r436 h child

theorem r433 {n : ℕ} (h : High n) (st : State n [4194271,2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2427847,1048573,228223,127] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r432 {n : ℕ} (h : High n) (st : State n [2427847,1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1048573,228223,131071,127] 2427848) : False := by
  apply step h st 68393471 27 [147311,178481,236297,285629,541763] [4194271,29212543,33292033,67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r433 h child
  · subst p; exact r434 h child
  · subst p; exact r437 h child
  · subst p; exact r438 h child

theorem r431 {n : ℕ} (h : High n) (st : State n [1048573,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,228223,131071,1933,157,127] 1048574) : False := by
  apply step h st 25949367 25 [1699,6449,8753,107399,147311,178481,208357,236297] [2427847,2552191,4194271,7855711]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r432 h child
  · subst p; exact r439 h child
  · subst p; exact r443 h child
  · subst p; exact r455 h child

theorem r430 {n : ℕ} (h : High n) (st : State n [3529240471,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [3529240471,638047,524287,131071] 3529240472) : False := by
  apply step h st 4449061967 33 [72795917,330379579] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r429 {n : ℕ} (h : High n) (st : State n [3529240471,2147483647,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [3529240471,2147483647,638047,524287,131071] 3529240472) : False := by
  apply step h st 6273704298 33 [464773,72795917,330379579] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r428 {n : ℕ} (h : High n) (st : State n [2147483647,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2147483647,638047,524287,228223,131071,1933] 2147483648) : False := by
  apply step h st 6362123570 33 [464773,72795917,330379579] [3529240471]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r429 h child

theorem r427 {n : ℕ} (h : High n) (st : State n [2147483647,2026893541,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2147483647,2026893541,638047,228223,131071] 2147483648) : False := by
  apply step h st 6925489554 33 [464773,109561813,330379579] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r426 {n : ℕ} (h : High n) (st : State n [2026893541,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2026893541,638047,228223,131071] 2026893542) : False := by
  apply step h st 4824743158 33 [109561813,330379579] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r427 h child

theorem r425 {n : ℕ} (h : High n) (st : State n [67108351,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [67108351,638047,524287,228223,1933] 67108352) : False := by
  exact heavy h st (by decide +kernel)

theorem r424 {n : ℕ} (h : High n) (st : State n [29212543,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [29212543,638047,524287,131071,1933] 29212544) : False := by
  exact heavy h st (by decide +kernel)

theorem r423 {n : ℕ} (h : High n) (st : State n [20417503,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [20417503,524287,228223,131071,1933] 20417504) : False := by
  exact heavy h st (by decide +kernel)

theorem r422 {n : ℕ} (h : High n) (st : State n [16777183,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [16777183,638047,228223,131071,1933] 16777184) : False := by
  exact heavy h st (by decide +kernel)

theorem r421 {n : ℕ} (h : High n) (st : State n [4194271,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,638047,524287,228223,1933] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r420 {n : ℕ} (h : High n) (st : State n [1048573,638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,638047,228223,131071,1933] 1048574) : False := by
  exact heavy h st (by decide +kernel)

theorem r419 {n : ℕ} (h : High n) (st : State n [638047,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,228223,131071,1933] 638048) : False := by
  apply step h st 4697127773 33 [107399,120091,178481,208357,236297,2304167,14203481,34946507,67870009,72795917,106677997,330379579] [1048573,4194271,16777183,20417503,29212543,67108351,2026893541,2147483647,3529240471]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e
  · subst p; exact r420 h child
  · subst p; exact r421 h child
  · subst p; exact r422 h child
  · subst p; exact r423 h child
  · subst p; exact r424 h child
  · subst p; exact r425 h child
  · subst p; exact r426 h child
  · subst p; exact r428 h child
  · subst p; exact r430 h child

theorem r418 {n : ℕ} (h : High n) (st : State n [606961,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,228223,131071,127] 606962) : False := by
  exact heavy h st (by decide +kernel)

theorem r417 {n : ℕ} (h : High n) (st : State n [524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,228223,131071,1933,157,127] 524288) : False := by
  apply step h st 10189383 24 [1699,61199,107399,178481,208357] [606961,638047,1048573,2427847,2552191,4194271,7855711]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e
  · subst p; exact r418 h child
  · subst p; exact r419 h child
  · subst p; exact r431 h child
  · subst p; exact r456 h child
  · subst p; exact r458 h child
  · subst p; exact r460 h child
  · subst p; exact r462 h child

theorem r416 {n : ℕ} (h : High n) (st : State n [228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [228223,131071,1933,157,127] 228224) : False := by
  apply step h st 4025751 22 [1699,21347,61199,107399,208357] [524287,606961,638047,2427847,2552191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r417 h child
  · subst p; exact r463 h child
  · subst p; exact r469 h child
  · subst p; exact r471 h child
  · subst p; exact r472 h child

theorem r415 {n : ℕ} (h : High n) (st : State n [131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [131071,1933,1783,157,127] 131072) : False := by
  apply step h st 1781334 21 [1699,21347,32933,61199] [228223,524287,606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r416 h child
  · subst p; exact r473 h child
  · subst p; exact r496 h child
  · subst p; exact r500 h child

theorem r414 {n : ℕ} (h : High n) (st : State n [39877,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [39877,1933,1783] 39878) : False := by
  exact heavy h st (by decide +kernel)

theorem r413 {n : ℕ} (h : High n) (st : State n [8191,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [8191,1933,1783,157,127] 8192) : False := by
  exact heavy h st (by decide +kernel)

theorem r412 {n : ℕ} (h : High n) (st : State n [5023,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [5023,1933,1783,127] 5024) : False := by
  exact heavy h st (by decide +kernel)

theorem r411 {n : ℕ} (h : High n) (st : State n [1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1933,1783,157,127] 1934) : False := by
  apply step h st 774759 20 [89,239,839,21347,32933] [5023,8191,39877,131071,228223,524287,606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e
  · subst p; exact r412 h child
  · subst p; exact r413 h child
  · subst p; exact r414 h child
  · subst p; exact r415 h child
  · subst p; exact r501 h child
  · subst p; exact r512 h child
  · subst p; exact r515 h child
  · subst p; exact r516 h child

theorem r410 {n : ℕ} (h : High n) (st : State n [1783,967,223,157,127,121,79,61,31,7,5,3] [1783,967,157,127] 1784) : False := by
  apply step h st 22528 15 [89,239,839] [1933,5023,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r411 h child
  · subst p; exact r517 h child
  · subst p; exact r525 h child

theorem r409 {n : ℕ} (h : High n) (st : State n [967,223,157,127,121,79,61,31,7,5,3] [967,223,157,127] 968) : False := by
  apply step h st 10976 14 [89,239] [1783,1933,5023,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r410 h child
  · subst p; exact r530 h child
  · subst p; exact r539 h child
  · subst p; exact r542 h child

theorem r408 {n : ℕ} (h : High n) (st : State n [313,223,157,127,121,79,61,31,7,5,3] [313,223,127,121] 314) : False := by
  exact heavy h st (by decide +kernel)

theorem r407 {n : ℕ} (h : High n) (st : State n [241,223,157,127,121,79,61,31,7,5,3] [241,223,157,127] 242) : False := by
  exact heavy h st (by decide +kernel)

theorem r406 {n : ℕ} (h : High n) (st : State n [223,157,127,121,79,61,31,7,5,3] [223,157,127,121] 224) : False := by
  apply step h st 5643 13 [89,239] [241,313,967,1783,5023]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r407 h child
  · subst p; exact r408 h child
  · subst p; exact r409 h child
  · subst p; exact r543 h child
  · subst p; exact r546 h child

theorem r405 {n : ℕ} (h : High n) (st : State n [157,127,121,79,61,31,7,5,3] [157,127,121,7] 158) : False := by
  apply step h st 1819 11 [] [223,241,313,967,1693,1777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r406 h child
  · subst p; exact r547 h child
  · subst p; exact r555 h child
  · subst p; exact r577 h child
  · subst p; exact r582 h child
  · subst p; exact r583 h child

theorem r404 {n : ℕ} (h : High n) (st : State n [127,121,79,61,31,7,5,3] [127,121,79,7] 128) : False := by
  apply step h st 927 10 [] [157,223,241,631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r405 h child
  · subst p; exact r584 h child
  · subst p; exact r595 h child
  · subst p; exact r597 h child

theorem r403 {n : ℕ} (h : High n) (st : State n [121,79,61,31,7,5,3] [121,79,7] 122) : False := by
  apply step h st 482 9 [] [127,157,223,241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r404 h child
  · subst p; exact r599 h child
  · subst p; exact r612 h child
  · subst p; exact r615 h child

theorem r402 {n : ℕ} (h : High n) (st : State n [79,61,31,7,5,3] [79,61,7] 80) : False := by
  apply step h st 345 9 [] [121,127,157,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r403 h child
  · subst p; exact r616 h child
  · subst p; exact r633 h child
  · subst p; exact r640 h child

theorem r401 {n : ℕ} (h : High n) (st : State n [61,31,7,5,3] [61,7,5] 62) : False := by
  apply step h st 241 8 [] [79,121,127,139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r402 h child
  · subst p; exact r641 h child
  · subst p; exact r657 h child
  · subst p; exact r661 h child
  · subst p; exact r662 h child

theorem r400 {n : ℕ} (h : High n) (st : State n [31,7,5,3] [31,7,5] 32) : False := by
  apply step h st 174 8 [] [61,79,127,139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r401 h child
  · subst p; exact r663 h child
  · subst p; exact r672 h child
  · subst p; exact r675 h child

theorem r399 {n : ℕ} (h : High n) (st : State n [223,151,19,7,5,3] [223,151] 224) : False := by
  apply step h st 295 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r398 {n : ℕ} (h : High n) (st : State n [151,19,7,5,3] [151,7] 152) : False := by
  apply step h st 253 8 [] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r399 h child

theorem r397 {n : ℕ} (h : High n) (st : State n [223,127,19,7,5,3] [223,127,19] 224) : False := by
  apply step h st 385 9 [23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r396 {n : ℕ} (h : High n) (st : State n [223,151,127,19,7,5,3] [223,151,127] 224) : False := by
  apply step h st 516 10 [23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r395 {n : ℕ} (h : High n) (st : State n [151,127,19,7,5,3] [151,127,7] 152) : False := by
  apply step h st 420 9 [23] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r396 h child

theorem r394 {n : ℕ} (h : High n) (st : State n [127,19,7,5,3] [127,19,7] 128) : False := by
  apply step h st 329 9 [23] [151,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r395 h child
  · subst p; exact r397 h child

theorem r393 {n : ℕ} (h : High n) (st : State n [223,37,19,7,5,3] [223,37] 224) : False := by
  apply step h st 1116 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r392 {n : ℕ} (h : High n) (st : State n [1777,127,37,19,7,5,3] [1777,37] 1778) : False := by
  apply step h st 2466 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.ComponentTable
