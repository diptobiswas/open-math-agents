import ComponentTable07

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r519 {n : ℕ} (h : High n) (st : State n [16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [16381,5023,1783,967,127] 16382) : False := by
  apply step h st 93025 17 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r520 h child

theorem r518 {n : ℕ} (h : High n) (st : State n [8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [8191,5023,1783,967,127] 8192) : False := by
  apply step h st 66181 17 [839] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r519 h child

theorem r517 {n : ℕ} (h : High n) (st : State n [5023,1783,967,223,157,127,121,79,61,31,7,5,3] [5023,1783,967,127] 5024) : False := by
  apply step h st 35970 16 [839] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r518 h child

theorem r516 {n : ℕ} (h : High n) (st : State n [638047,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,1933,1783] 638048) : False := by
  apply step h st 718318 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r515 {n : ℕ} (h : High n) (st : State n [606961,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,1783,127] 606962) : False := by
  apply step h st 722484 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r514 {n : ℕ} (h : High n) (st : State n [638047,524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,1933,1783] 638048) : False := by
  apply step h st 998829 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r513 {n : ℕ} (h : High n) (st : State n [606961,524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,1783,127] 606962) : False := by
  apply step h st 1005548 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r512 {n : ℕ} (h : High n) (st : State n [524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,1933,1783,157,127] 524288) : False := by
  apply step h st 1030826 20 [32933] [606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r513 h child
  · subst p; exact r514 h child

theorem r511 {n : ℕ} (h : High n) (st : State n [638047,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,228223,1933] 638048) : False := by
  apply step h st 1048246 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r510 {n : ℕ} (h : High n) (st : State n [606961,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,228223,127] 606962) : False := by
  apply step h st 1057141 21 [61199] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r509 {n : ℕ} (h : High n) (st : State n [1048573,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,228223,1933,157,127] 1048574) : False := by
  apply step h st 1697792 21 [1699] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r508 {n : ℕ} (h : High n) (st : State n [1048573,638047,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,638047,228223,1933] 1048574) : False := by
  apply step h st 1796750 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r507 {n : ℕ} (h : High n) (st : State n [638047,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,228223,1933] 638048) : False := by
  apply step h st 1572245 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r508 h child

theorem r506 {n : ℕ} (h : High n) (st : State n [1213921,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,524287,228223,127] 1213922) : False := by
  apply step h st 1783497 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r505 {n : ℕ} (h : High n) (st : State n [1213921,1048573,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,1048573,228223,127] 1213922) : False := by
  apply step h st 2078037 21 [107399] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r504 {n : ℕ} (h : High n) (st : State n [1048573,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,606961,228223,127] 1048574) : False := by
  apply step h st 1818608 21 [] [1213921]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r505 h child

theorem r503 {n : ℕ} (h : High n) (st : State n [606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,228223,127] 606962) : False := by
  apply step h st 1588956 21 [61199] [1048573,1213921]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r504 h child
  · subst p; exact r506 h child

theorem r502 {n : ℕ} (h : High n) (st : State n [524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,228223,1933,157,127] 524288) : False := by
  apply step h st 1521792 21 [1699,61199] [606961,638047,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r503 h child
  · subst p; exact r507 h child
  · subst p; exact r509 h child

theorem r501 {n : ℕ} (h : High n) (st : State n [228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [228223,1933,157,127] 228224) : False := by
  apply step h st 1080397 21 [21347,61199] [524287,606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r502 h child
  · subst p; exact r510 h child
  · subst p; exact r511 h child

theorem r500 {n : ℕ} (h : High n) (st : State n [638047,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,131071,1933,1783] 638048) : False := by
  apply step h st 1907184 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r499 {n : ℕ} (h : High n) (st : State n [1811527,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,606961,131071] 1811528) : False := by
  apply step h st 1811528 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r498 {n : ℕ} (h : High n) (st : State n [1811527,1213921,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,131071] 1811528) : False := by
  apply step h st 2067854 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r497 {n : ℕ} (h : High n) (st : State n [1213921,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,131071,1783,127] 1213922) : False := by
  apply step h st 2227191 22 [] [1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r498 h child

theorem r496 {n : ℕ} (h : High n) (st : State n [606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,131071,1783,127] 606962) : False := by
  apply step h st 1931829 21 [61199] [1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r497 h child
  · subst p; exact r499 h child

theorem r495 {n : ℕ} (h : High n) (st : State n [2552191,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,524287,131071,1933,1783] 2552192) : False := by
  apply step h st 2552192 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r494 {n : ℕ} (h : High n) (st : State n [2427847,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,524287,131071,1783,127] 2427848) : False := by
  apply step h st 2527056 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r493 {n : ℕ} (h : High n) (st : State n [2427847,1811527,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1811527,524287,131071] 2427848) : False := by
  apply step h st 2427848 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r492 {n : ℕ} (h : High n) (st : State n [1811527,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,524287,131071,1933,157] 1811528) : False := by
  apply step h st 2592636 22 [] [2427847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r493 h child

theorem r491 {n : ℕ} (h : High n) (st : State n [2552191,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,1048573,131071,1933,1783] 2552192) : False := by
  apply step h st 3039227 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r490 {n : ℕ} (h : High n) (st : State n [2427847,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1048573,131071,1783,127] 2427848) : False := by
  apply step h st 3052525 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r489 {n : ℕ} (h : High n) (st : State n [2427847,1811527,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1811527,1048573,131071] 2427848) : False := by
  apply step h st 2974460 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r488 {n : ℕ} (h : High n) (st : State n [1811527,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1048573,131071,1933,157] 1811528) : False := by
  apply step h st 3148732 22 [] [2427847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r489 h child

theorem r487 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,131071,1933,1783,157,127] 1048574) : False := by
  apply step h st 3201118 22 [1699] [1811527,2427847,2552191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r488 h child
  · subst p; exact r490 h child
  · subst p; exact r491 h child

theorem r486 {n : ℕ} (h : High n) (st : State n [1048573,638047,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,638047,131071,1933,1783] 1048574) : False := by
  apply step h st 4080475 22 [208357] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r485 {n : ℕ} (h : High n) (st : State n [638047,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,131071,1933,1783] 638048) : False := by
  apply step h st 3192958 22 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r486 h child

theorem r484 {n : ℕ} (h : High n) (st : State n [1811527,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,606961,524287,131071] 1811528) : False := by
  apply step h st 3197988 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r483 {n : ℕ} (h : High n) (st : State n [1811527,1213921,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,524287,131071] 1811528) : False := by
  apply step h st 4097544 22 [186757] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r482 {n : ℕ} (h : High n) (st : State n [1213921,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,524287,131071,1783,127] 1213922) : False := by
  apply step h st 4022291 22 [186757] [1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r483 h child

theorem r481 {n : ℕ} (h : High n) (st : State n [4194271,1811527,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1811527,1048573,606961] 4194272) : False := by
  apply step h st 4687019 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r480 {n : ℕ} (h : High n) (st : State n [1811527,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1048573,606961,131071] 1811528) : False := by
  apply step h st 4287731 23 [] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r481 h child

theorem r479 {n : ℕ} (h : High n) (st : State n [4194271,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1213921,1048573,1783,127] 4194272) : False := by
  apply step h st 6117526 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r478 {n : ℕ} (h : High n) (st : State n [4194271,1811527,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1811527,1213921,1048573] 4194272) : False := by
  apply step h st 6910505 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r477 {n : ℕ} (h : High n) (st : State n [1811527,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,1048573,131071] 1811528) : False := by
  apply step h st 6076235 23 [186757] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r478 h child

theorem r476 {n : ℕ} (h : High n) (st : State n [1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,1048573,131071,1783,127] 1213922) : False := by
  apply step h st 5540326 23 [186757] [1811527,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r477 h child
  · subst p; exact r479 h child

theorem r475 {n : ℕ} (h : High n) (st : State n [1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,606961,131071,1783,127] 1048574) : False := by
  apply step h st 4178227 22 [] [1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r476 h child
  · subst p; exact r480 h child

theorem r474 {n : ℕ} (h : High n) (st : State n [606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,131071,1783,127] 606962) : False := by
  apply step h st 3252501 22 [61199] [1048573,1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r475 h child
  · subst p; exact r482 h child
  · subst p; exact r484 h child

theorem r473 {n : ℕ} (h : High n) (st : State n [524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,131071,1933,1783,157,127] 524288) : False := by
  apply step h st 2688204 22 [1699,32933,61199] [606961,638047,1048573,1811527,2427847,2552191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r474 h child
  · subst p; exact r485 h child
  · subst p; exact r487 h child
  · subst p; exact r492 h child
  · subst p; exact r494 h child
  · subst p; exact r495 h child

theorem r472 {n : ℕ} (h : High n) (st : State n [2552191,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,228223,131071,1933] 2552192) : False := by
  apply step h st 3888791 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r471 {n : ℕ} (h : High n) (st : State n [2427847,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,228223,131071,127] 2427848) : False := by
  apply step h st 3914246 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r470 {n : ℕ} (h : High n) (st : State n [4194271,638047,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,638047,228223,1933] 4194272) : False := by
  apply step h st 7177418 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r469 {n : ℕ} (h : High n) (st : State n [638047,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,228223,131071,1933] 638048) : False := by
  apply step h st 6281635 23 [107399,208357] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r470 h child

theorem r468 {n : ℕ} (h : High n) (st : State n [4194271,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,606961,228223,127] 4194272) : False := by
  apply step h st 7539389 23 [34933] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r467 {n : ℕ} (h : High n) (st : State n [9711367,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [9711367,228223,131071,127] 9711368) : False := by
  apply step h st 13284435 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r466 {n : ℕ} (h : High n) (st : State n [9711367,4194271,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [9711367,4194271,228223,127] 9711368) : False := by
  apply step h st 18048033 25 [147311] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r465 {n : ℕ} (h : High n) (st : State n [4194271,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1213921,228223,127] 4194272) : False := by
  apply step h st 15627757 24 [178481] [9711367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r466 h child

theorem r464 {n : ℕ} (h : High n) (st : State n [1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,228223,131071,127] 1213922) : False := by
  apply step h st 11925052 24 [107399,178481,186757] [4194271,9711367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r465 h child
  · subst p; exact r467 h child

theorem r463 {n : ℕ} (h : High n) (st : State n [606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,228223,131071,127] 606962) : False := by
  apply step h st 6557158 23 [34933,61199,107399] [1213921,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r464 h child
  · subst p; exact r468 h child

theorem r462 {n : ℕ} (h : High n) (st : State n [7855711,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,524287,228223,131071,157] 7855712) : False := by
  apply step h st 9702239 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r461 {n : ℕ} (h : High n) (st : State n [7855711,4194271,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,4194271,524287,228223,157] 7855712) : False := by
  apply step h st 11622641 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r460 {n : ℕ} (h : High n) (st : State n [4194271,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,524287,228223,1933,157,127] 4194272) : False := by
  apply step h st 12013442 24 [6449,178481] [7855711]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r461 h child

theorem r459 {n : ℕ} (h : High n) (st : State n [4194271,2552191,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2552191,524287,228223,1933] 4194272) : False := by
  apply step h st 14893278 24 [28201,178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r458 {n : ℕ} (h : High n) (st : State n [2552191,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,524287,228223,131071,1933] 2552192) : False := by
  apply step h st 11880095 24 [28201,178481,208357] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r459 h child

theorem r457 {n : ℕ} (h : High n) (st : State n [4194271,2427847,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2427847,524287,228223,127] 4194272) : False := by
  apply step h st 15218152 24 [178481,285629] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r456 {n : ℕ} (h : High n) (st : State n [2427847,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,524287,228223,131071,127] 2427848) : False := by
  apply step h st 12085902 24 [178481,285629] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r457 h child

end UnitaryResearch.ComponentTable
