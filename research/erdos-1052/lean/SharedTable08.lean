import SharedTable07

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r520 {n : ℕ} (h : High n) (st : State n [16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [16381,5023,1783,967,127] 16382) : False := by
  apply step h st 93025 17 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r521 h child

theorem r519 {n : ℕ} (h : High n) (st : State n [8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [8191,5023,1783,967,127] 8192) : False := by
  apply step h st 66181 17 [839] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r520 h child

theorem r518 {n : ℕ} (h : High n) (st : State n [5023,1783,967,223,157,127,121,79,61,31,7,5,3] [5023,1783,967,127] 5024) : False := by
  apply step h st 35970 16 [839] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r519 h child

theorem r517 {n : ℕ} (h : High n) (st : State n [638047,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,1933,1783] 638048) : False := by
  apply step h st 718318 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r516 {n : ℕ} (h : High n) (st : State n [606961,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,1783,127] 606962) : False := by
  apply step h st 722484 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r515 {n : ℕ} (h : High n) (st : State n [638047,524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,1933,1783] 638048) : False := by
  apply step h st 998830 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r514 {n : ℕ} (h : High n) (st : State n [606961,524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,1783,127] 606962) : False := by
  apply step h st 1005548 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r513 {n : ℕ} (h : High n) (st : State n [524287,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,1933,1783,157,127] 524288) : False := by
  apply step h st 1030826 20 [32933] [606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r514 h child
  · subst p; exact r515 h child

theorem r512 {n : ℕ} (h : High n) (st : State n [638047,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,228223,1933] 638048) : False := by
  apply step h st 1048246 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r511 {n : ℕ} (h : High n) (st : State n [606961,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,228223,127] 606962) : False := by
  apply step h st 1057141 21 [61199] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r510 {n : ℕ} (h : High n) (st : State n [1048573,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,228223,1933,157,127] 1048574) : False := by
  apply step h st 1697792 21 [1699] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r509 {n : ℕ} (h : High n) (st : State n [1048573,638047,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,638047,228223,1933] 1048574) : False := by
  apply step h st 1796751 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r508 {n : ℕ} (h : High n) (st : State n [638047,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,228223,1933] 638048) : False := by
  apply step h st 1572245 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r509 h child

theorem r507 {n : ℕ} (h : High n) (st : State n [1213921,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,524287,228223,127] 1213922) : False := by
  apply step h st 1783498 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r506 {n : ℕ} (h : High n) (st : State n [1213921,1048573,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,1048573,228223,127] 1213922) : False := by
  apply step h st 2078039 21 [107399] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r505 {n : ℕ} (h : High n) (st : State n [1048573,606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,606961,228223,127] 1048574) : False := by
  apply step h st 1818608 21 [] [1213921]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r506 h child

theorem r504 {n : ℕ} (h : High n) (st : State n [606961,524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,228223,127] 606962) : False := by
  apply step h st 1588956 21 [61199] [1048573,1213921]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r505 h child
  · subst p; exact r507 h child

theorem r503 {n : ℕ} (h : High n) (st : State n [524287,228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,228223,1933,157,127] 524288) : False := by
  apply step h st 1521792 21 [1699,61199] [606961,638047,1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r504 h child
  · subst p; exact r508 h child
  · subst p; exact r510 h child

theorem r502 {n : ℕ} (h : High n) (st : State n [228223,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [228223,1933,157,127] 228224) : False := by
  apply step h st 1080397 21 [21347,61199] [524287,606961,638047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r503 h child
  · subst p; exact r511 h child
  · subst p; exact r512 h child

theorem r501 {n : ℕ} (h : High n) (st : State n [638047,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,131071,1933,1783] 638048) : False := by
  apply step h st 1907185 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r500 {n : ℕ} (h : High n) (st : State n [1811527,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,606961,131071] 1811528) : False := by
  apply step h st 1811528 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r499 {n : ℕ} (h : High n) (st : State n [1811527,1213921,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,131071] 1811528) : False := by
  apply step h st 2067855 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r498 {n : ℕ} (h : High n) (st : State n [1213921,606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,131071,1783,127] 1213922) : False := by
  apply step h st 2227192 22 [] [1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r499 h child

theorem r497 {n : ℕ} (h : High n) (st : State n [606961,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,131071,1783,127] 606962) : False := by
  apply step h st 1931830 21 [61199] [1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r498 h child
  · subst p; exact r500 h child

theorem r496 {n : ℕ} (h : High n) (st : State n [2552191,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,524287,131071,1933,1783] 2552192) : False := by
  apply step h st 2552192 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r495 {n : ℕ} (h : High n) (st : State n [2427847,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,524287,131071,1783,127] 2427848) : False := by
  apply step h st 2527058 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r494 {n : ℕ} (h : High n) (st : State n [2427847,1811527,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1811527,524287,131071] 2427848) : False := by
  apply step h st 2427848 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r493 {n : ℕ} (h : High n) (st : State n [1811527,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,524287,131071,1933,157] 1811528) : False := by
  apply step h st 2592637 22 [] [2427847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r494 h child

theorem r492 {n : ℕ} (h : High n) (st : State n [2552191,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,1048573,131071,1933,1783] 2552192) : False := by
  apply step h st 3039229 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r491 {n : ℕ} (h : High n) (st : State n [2427847,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1048573,131071,1783,127] 2427848) : False := by
  apply step h st 3052527 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r490 {n : ℕ} (h : High n) (st : State n [2427847,1811527,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,1811527,1048573,131071] 2427848) : False := by
  apply step h st 2974462 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r489 {n : ℕ} (h : High n) (st : State n [1811527,1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1048573,131071,1933,157] 1811528) : False := by
  apply step h st 3148735 22 [] [2427847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r490 h child

theorem r488 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,131071,1933,1783,157,127] 1048574) : False := by
  apply step h st 3201120 22 [1699] [1811527,2427847,2552191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r489 h child
  · subst p; exact r491 h child
  · subst p; exact r492 h child

theorem r487 {n : ℕ} (h : High n) (st : State n [1048573,638047,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,638047,131071,1933,1783] 1048574) : False := by
  apply step h st 4080479 22 [208357] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r486 {n : ℕ} (h : High n) (st : State n [638047,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,524287,131071,1933,1783] 638048) : False := by
  apply step h st 3192960 22 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r487 h child

theorem r485 {n : ℕ} (h : High n) (st : State n [1811527,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,606961,524287,131071] 1811528) : False := by
  apply step h st 3197990 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r484 {n : ℕ} (h : High n) (st : State n [1811527,1213921,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,524287,131071] 1811528) : False := by
  apply step h st 4097549 22 [186757] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r483 {n : ℕ} (h : High n) (st : State n [1213921,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,524287,131071,1783,127] 1213922) : False := by
  apply step h st 4022294 22 [186757] [1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r484 h child

theorem r482 {n : ℕ} (h : High n) (st : State n [4194271,1811527,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1811527,1048573,606961] 4194272) : False := by
  apply step h st 4687024 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r481 {n : ℕ} (h : High n) (st : State n [1811527,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1048573,606961,131071] 1811528) : False := by
  apply step h st 4287735 23 [] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r482 h child

theorem r480 {n : ℕ} (h : High n) (st : State n [4194271,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1213921,1048573,1783,127] 4194272) : False := by
  apply step h st 6117534 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r479 {n : ℕ} (h : High n) (st : State n [4194271,1811527,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1811527,1213921,1048573] 4194272) : False := by
  apply step h st 6910517 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r478 {n : ℕ} (h : High n) (st : State n [1811527,1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1811527,1213921,1048573,131071] 1811528) : False := by
  apply step h st 6076245 23 [186757] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r479 h child

theorem r477 {n : ℕ} (h : High n) (st : State n [1213921,1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,1048573,131071,1783,127] 1213922) : False := by
  apply step h st 5540332 23 [186757] [1811527,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r478 h child
  · subst p; exact r480 h child

theorem r476 {n : ℕ} (h : High n) (st : State n [1048573,606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1048573,606961,131071,1783,127] 1048574) : False := by
  apply step h st 4178231 22 [] [1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r477 h child
  · subst p; exact r481 h child

theorem r475 {n : ℕ} (h : High n) (st : State n [606961,524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,524287,131071,1783,127] 606962) : False := by
  apply step h st 3252503 22 [61199] [1048573,1213921,1811527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r476 h child
  · subst p; exact r483 h child
  · subst p; exact r485 h child

theorem r474 {n : ℕ} (h : High n) (st : State n [524287,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [524287,131071,1933,1783,157,127] 524288) : False := by
  apply step h st 2688205 22 [1699,32933,61199] [606961,638047,1048573,1811527,2427847,2552191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r475 h child
  · subst p; exact r486 h child
  · subst p; exact r488 h child
  · subst p; exact r493 h child
  · subst p; exact r495 h child
  · subst p; exact r496 h child

theorem r473 {n : ℕ} (h : High n) (st : State n [2552191,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,228223,131071,1933] 2552192) : False := by
  apply step h st 3888795 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r472 {n : ℕ} (h : High n) (st : State n [2427847,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,228223,131071,127] 2427848) : False := by
  apply step h st 3914250 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r471 {n : ℕ} (h : High n) (st : State n [4194271,638047,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,638047,228223,1933] 4194272) : False := by
  apply step h st 7177431 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r470 {n : ℕ} (h : High n) (st : State n [638047,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [638047,228223,131071,1933] 638048) : False := by
  apply step h st 6281645 23 [107399,208357] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r471 h child

theorem r469 {n : ℕ} (h : High n) (st : State n [4194271,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,606961,228223,127] 4194272) : False := by
  apply step h st 7539403 23 [34933] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r468 {n : ℕ} (h : High n) (st : State n [9711367,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [9711367,228223,131071,127] 9711368) : False := by
  apply step h st 13284479 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r467 {n : ℕ} (h : High n) (st : State n [9711367,4194271,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [9711367,4194271,228223,127] 9711368) : False := by
  apply step h st 18048114 25 [147311] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r466 {n : ℕ} (h : High n) (st : State n [4194271,1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,1213921,228223,127] 4194272) : False := by
  apply step h st 15627818 24 [178481] [9711367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r467 h child

theorem r465 {n : ℕ} (h : High n) (st : State n [1213921,606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [1213921,228223,131071,127] 1213922) : False := by
  apply step h st 11925088 24 [107399,178481,186757] [4194271,9711367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r466 h child
  · subst p; exact r468 h child

theorem r464 {n : ℕ} (h : High n) (st : State n [606961,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [606961,228223,131071,127] 606962) : False := by
  apply step h st 6557168 23 [34933,61199,107399] [1213921,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r465 h child
  · subst p; exact r469 h child

theorem r463 {n : ℕ} (h : High n) (st : State n [7855711,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,524287,228223,131071,157] 7855712) : False := by
  apply step h st 9702259 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r462 {n : ℕ} (h : High n) (st : State n [7855711,4194271,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [7855711,4194271,524287,228223,157] 7855712) : False := by
  apply step h st 11622670 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r461 {n : ℕ} (h : High n) (st : State n [4194271,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,524287,228223,1933,157,127] 4194272) : False := by
  apply step h st 12013469 24 [6449,178481] [7855711]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r462 h child

theorem r460 {n : ℕ} (h : High n) (st : State n [4194271,2552191,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2552191,524287,228223,1933] 4194272) : False := by
  apply step h st 14893326 24 [28201,178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r459 {n : ℕ} (h : High n) (st : State n [2552191,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2552191,524287,228223,131071,1933] 2552192) : False := by
  apply step h st 11880125 24 [28201,178481,208357] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r460 h child

theorem r458 {n : ℕ} (h : High n) (st : State n [4194271,2427847,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [4194271,2427847,524287,228223,127] 4194272) : False := by
  apply step h st 15218202 24 [178481,285629] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r457 {n : ℕ} (h : High n) (st : State n [2427847,524287,228223,131071,1933,1783,967,223,157,127,121,79,61,31,7,5,3] [2427847,524287,228223,131071,127] 2427848) : False := by
  apply step h st 12085934 24 [178481,285629] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r458 h child

end UnitaryResearch.SharedTable
