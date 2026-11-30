import ComponentTable06

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r583 {n : ℕ} (h : High n) (st : State n [1777,157,127,121,79,61,31,7,5,3] [1777,157,121] 1778) : False := by
  apply step h st 1778 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r582 {n : ℕ} (h : High n) (st : State n [1693,157,127,121,79,61,31,7,5,3] [1693,157,127] 1694) : False := by
  apply step h st 1694 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r581 {n : ℕ} (h : High n) (st : State n [2197,1933,967,157,127,121,79,61,31,7,5,3] [2197,1933,127] 2198) : False := by
  apply step h st 2198 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r580 {n : ℕ} (h : High n) (st : State n [1933,967,157,127,121,79,61,31,7,5,3] [1933,157,127,7] 1934) : False := by
  apply step h st 2377 12 [89] [2197]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r581 h child

theorem r579 {n : ℕ} (h : High n) (st : State n [1933,1777,967,157,127,121,79,61,31,7,5,3] [1933,1777,157] 1934) : False := by
  apply step h st 2229 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r578 {n : ℕ} (h : High n) (st : State n [1777,967,157,127,121,79,61,31,7,5,3] [1777,967,157] 1778) : False := by
  apply step h st 1999 11 [] [1933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r579 h child

theorem r577 {n : ℕ} (h : High n) (st : State n [967,157,127,121,79,61,31,7,5,3] [967,157,127,7] 968) : False := by
  apply step h st 2156 12 [89] [1777,1933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r578 h child
  · subst p; exact r580 h child

theorem r576 {n : ℕ} (h : High n) (st : State n [3583,2503,313,157,127,121,79,61,31,7,5,3] [3583,2503,127,121] 3584) : False := by
  apply step h st 4392 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r575 {n : ℕ} (h : High n) (st : State n [2503,313,157,127,121,79,61,31,7,5,3] [2503,127,121,7] 2504) : False := by
  apply step h st 3985 12 [] [3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r576 h child

theorem r574 {n : ℕ} (h : High n) (st : State n [2503,1777,313,157,127,121,79,61,31,7,5,3] [2503,1777,121] 2504) : False := by
  apply step h st 4083 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r573 {n : ℕ} (h : High n) (st : State n [1777,313,157,127,121,79,61,31,7,5,3] [1777,313,121] 1778) : False := by
  apply step h st 3511 12 [89] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r574 h child

theorem r572 {n : ℕ} (h : High n) (st : State n [2503,1693,313,157,127,121,79,61,31,7,5,3] [2503,1693,127] 2504) : False := by
  apply step h st 4131 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r571 {n : ℕ} (h : High n) (st : State n [1693,313,157,127,121,79,61,31,7,5,3] [1693,313,127] 1694) : False := by
  apply step h st 3546 12 [89] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r572 h child

theorem r570 {n : ℕ} (h : High n) (st : State n [3583,967,313,157,127,121,79,61,31,7,5,3] [3583,967,313,127] 3584) : False := by
  apply step h st 5718 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r569 {n : ℕ} (h : High n) (st : State n [3583,2503,967,313,157,127,121,79,61,31,7,5,3] [3583,2503,967,127] 3584) : False := by
  apply step h st 7062 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r568 {n : ℕ} (h : High n) (st : State n [2503,967,313,157,127,121,79,61,31,7,5,3] [2503,967,127,7] 2504) : False := by
  apply step h st 6066 13 [239] [3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r569 h child

theorem r567 {n : ℕ} (h : High n) (st : State n [3583,1933,967,313,157,127,121,79,61,31,7,5,3] [3583,1933,313,127] 3584) : False := by
  apply step h st 7588 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r566 {n : ℕ} (h : High n) (st : State n [8191,2503,1933,967,313,157,127,121,79,61,31,7,5,3] [8191,2503,1933,127,7] 8192) : False := by
  apply step h st 10455 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r565 {n : ℕ} (h : High n) (st : State n [8191,3583,2503,1933,967,313,157,127,121,79,61,31,7,5,3] [8191,3583,2503,1933,127] 8192) : False := by
  apply step h st 13207 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r564 {n : ℕ} (h : High n) (st : State n [3583,2503,1933,967,313,157,127,121,79,61,31,7,5,3] [3583,2503,1933,127] 3584) : False := by
  apply step h st 10152 14 [239] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r565 h child

theorem r563 {n : ℕ} (h : High n) (st : State n [2503,1933,967,313,157,127,121,79,61,31,7,5,3] [2503,1933,127,7] 2504) : False := by
  apply step h st 8213 14 [239,547] [3583,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r564 h child
  · subst p; exact r566 h child

theorem r562 {n : ℕ} (h : High n) (st : State n [1933,967,313,157,127,121,79,61,31,7,5,3] [1933,313,127,7] 1934) : False := by
  apply step h st 6450 13 [89,239,337] [2503,3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r563 h child
  · subst p; exact r567 h child

theorem r561 {n : ℕ} (h : High n) (st : State n [2503,1777,967,313,157,127,121,79,61,31,7,5,3] [2503,1777,967] 2504) : False := by
  apply step h st 7064 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r560 {n : ℕ} (h : High n) (st : State n [8191,2503,1933,1777,967,313,157,127,121,79,61,31,7,5,3] [8191,2503,1933,1777] 8192) : False := by
  apply step h st 15454 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r559 {n : ℕ} (h : High n) (st : State n [2503,1933,1777,967,313,157,127,121,79,61,31,7,5,3] [2503,1933,1777] 2504) : False := by
  apply step h st 11129 14 [] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r560 h child

theorem r558 {n : ℕ} (h : High n) (st : State n [1933,1777,967,313,157,127,121,79,61,31,7,5,3] [1933,1777,313] 1934) : False := by
  apply step h st 7705 13 [89] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r559 h child

theorem r557 {n : ℕ} (h : High n) (st : State n [1777,967,313,157,127,121,79,61,31,7,5,3] [1777,967,313] 1778) : False := by
  apply step h st 5510 13 [89] [1933,2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r558 h child
  · subst p; exact r561 h child

theorem r556 {n : ℕ} (h : High n) (st : State n [967,313,157,127,121,79,61,31,7,5,3] [967,313,127,7] 968) : False := by
  apply step h st 5047 13 [89,239,337] [1777,1933,2503,3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r557 h child
  · subst p; exact r562 h child
  · subst p; exact r568 h child
  · subst p; exact r570 h child

theorem r555 {n : ℕ} (h : High n) (st : State n [313,157,127,121,79,61,31,7,5,3] [313,127,121,7] 314) : False := by
  apply step h st 3518 12 [89] [967,1693,1777,2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r556 h child
  · subst p; exact r571 h child
  · subst p; exact r573 h child
  · subst p; exact r575 h child

theorem r554 {n : ℕ} (h : High n) (st : State n [5023,3583,241,157,127,121,79,61,31,7,5,3] [5023,3583,241,127] 5024) : False := by
  apply step h st 6054 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r553 {n : ℕ} (h : High n) (st : State n [3583,241,157,127,121,79,61,31,7,5,3] [3583,241,157,127] 3584) : False := by
  apply step h st 5502 13 [239] [5023]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r554 h child

theorem r552 {n : ℕ} (h : High n) (st : State n [3373,241,157,127,121,79,61,31,7,5,3] [3373,157,127] 3374) : False := by
  apply step h st 4622 13 [239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r551 {n : ℕ} (h : High n) (st : State n [2197,241,157,127,121,79,61,31,7,5,3] [2197,241,127] 2198) : False := by
  apply step h st 4987 13 [191,239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r550 {n : ℕ} (h : High n) (st : State n [5023,1777,241,157,127,121,79,61,31,7,5,3] [5023,1777,241] 5024) : False := by
  apply step h st 5887 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r549 {n : ℕ} (h : High n) (st : State n [1777,241,157,127,121,79,61,31,7,5,3] [1777,241,157] 1778) : False := by
  apply step h st 5270 13 [47,89] [5023]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r550 h child

theorem r548 {n : ℕ} (h : High n) (st : State n [313,241,157,127,121,79,61,31,7,5,3] [313,241,127,7] 314) : False := by
  exact heavy h st (by decide +kernel)

theorem r547 {n : ℕ} (h : High n) (st : State n [241,157,127,121,79,61,31,7,5,3] [241,157,127,7] 242) : False := by
  apply step h st 4878 13 [37,47,89,239] [313,1777,2197,3373,3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r548 h child
  · subst p; exact r549 h child
  · subst p; exact r551 h child
  · subst p; exact r552 h child
  · subst p; exact r553 h child

theorem r546 {n : ℕ} (h : High n) (st : State n [5023,223,157,127,121,79,61,31,7,5,3] [5023,223,127,121] 5024) : False := by
  apply step h st 6225 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r545 {n : ℕ} (h : High n) (st : State n [8191,5023,1783,223,157,127,121,79,61,31,7,5,3] [8191,5023,1783,127,121] 8192) : False := by
  apply step h st 11245 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r544 {n : ℕ} (h : High n) (st : State n [5023,1783,223,157,127,121,79,61,31,7,5,3] [5023,1783,127,121] 5024) : False := by
  apply step h st 8778 14 [] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r545 h child

theorem r543 {n : ℕ} (h : High n) (st : State n [1783,223,157,127,121,79,61,31,7,5,3] [1783,157,127,121] 1784) : False := by
  apply step h st 7662 13 [89,239] [5023]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r544 h child

theorem r542 {n : ℕ} (h : High n) (st : State n [8191,967,223,157,127,121,79,61,31,7,5,3] [8191,967,223,157,127] 8192) : False := by
  apply step h st 14414 14 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r541 {n : ℕ} (h : High n) (st : State n [16381,8191,5023,967,223,157,127,121,79,61,31,7,5,3] [16381,5023,967,223,127] 16382) : False := by
  apply step h st 19686 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r540 {n : ℕ} (h : High n) (st : State n [8191,5023,967,223,157,127,121,79,61,31,7,5,3] [8191,5023,967,223,127] 8192) : False := by
  apply step h st 18130 15 [] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r541 h child

theorem r539 {n : ℕ} (h : High n) (st : State n [5023,967,223,157,127,121,79,61,31,7,5,3] [5023,967,223,127] 5024) : False := by
  apply step h st 13419 14 [] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r540 h child

theorem r538 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,1933,967,223,157,127,121,79,61,31,7,5,3] [32761,1933,223,157,127] 32762) : False := by
  apply step h st 38617 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r537 {n : ℕ} (h : High n) (st : State n [16381,8191,1933,967,223,157,127,121,79,61,31,7,5,3] [16381,1933,223,157,127] 16382) : False := by
  apply step h st 35619 16 [1679] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r538 h child

theorem r536 {n : ℕ} (h : High n) (st : State n [8191,1933,967,223,157,127,121,79,61,31,7,5,3] [8191,1933,223,157,127] 8192) : False := by
  apply step h st 30831 15 [1679] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r537 h child

theorem r535 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,8191,5023,1933,967,223,157,127,121,79,61,31,7,5,3] [65521,5023,1933,223,127] 65522) : False := by
  apply step h st 94460 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r534 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,5023,1933,967,223,157,127,121,79,61,31,7,5,3] [32761,5023,1933,223,127] 32762) : False := by
  apply step h st 85641 17 [4357] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r535 h child

theorem r533 {n : ℕ} (h : High n) (st : State n [16381,8191,5023,1933,967,223,157,127,121,79,61,31,7,5,3] [16381,5023,1933,223,127] 16382) : False := by
  apply step h st 72167 17 [1679,4357] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r534 h child

theorem r532 {n : ℕ} (h : High n) (st : State n [8191,5023,1933,967,223,157,127,121,79,61,31,7,5,3] [8191,5023,1933,223,127] 8192) : False := by
  apply step h st 54894 16 [1679] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r533 h child

theorem r531 {n : ℕ} (h : High n) (st : State n [5023,1933,967,223,157,127,121,79,61,31,7,5,3] [5023,1933,223,127] 5024) : False := by
  apply step h st 31821 15 [1679] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r532 h child

theorem r530 {n : ℕ} (h : High n) (st : State n [1933,967,223,157,127,121,79,61,31,7,5,3] [1933,223,157,127] 1934) : False := by
  apply step h st 20828 15 [89,239] [5023,8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r531 h child
  · subst p; exact r536 h child

theorem r529 {n : ℕ} (h : High n) (st : State n [39877,16381,8191,1783,967,223,157,127,121,79,61,31,7,5,3] [39877,16381,1783,967] 39878) : False := by
  apply step h st 39878 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r528 {n : ℕ} (h : High n) (st : State n [39877,32761,16381,8191,1783,967,223,157,127,121,79,61,31,7,5,3] [39877,32761,1783,967] 39878) : False := by
  apply step h st 40822 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r527 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,1783,967,223,157,127,121,79,61,31,7,5,3] [32761,1783,967,157,127] 32762) : False := by
  apply step h st 43882 16 [] [39877]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r528 h child

theorem r526 {n : ℕ} (h : High n) (st : State n [16381,8191,1783,967,223,157,127,121,79,61,31,7,5,3] [16381,1783,967,157,127] 16382) : False := by
  apply step h st 40051 16 [] [32761,39877]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r527 h child
  · subst p; exact r529 h child

theorem r525 {n : ℕ} (h : High n) (st : State n [8191,1783,967,223,157,127,121,79,61,31,7,5,3] [8191,1783,967,157,127] 8192) : False := by
  apply step h st 34097 16 [839] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r526 h child

theorem r524 {n : ℕ} (h : High n) (st : State n [131071,65521,32761,16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [131071,65521,5023,1783,967,127] 131072) : False := by
  apply step h st 164807 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r523 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,32761,16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [131071,131041,5023,1783,967,127] 131072) : False := by
  apply step h st 178867 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r522 {n : ℕ} (h : High n) (st : State n [131041,65521,32761,16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [131041,5023,1783,967,127] 131042) : False := by
  apply step h st 144209 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r523 h child

theorem r521 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [65521,5023,1783,967,127] 65522) : False := by
  apply step h st 133699 18 [] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r522 h child
  · subst p; exact r524 h child

theorem r520 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,5023,1783,967,223,157,127,121,79,61,31,7,5,3] [32761,5023,1783,967,127] 32762) : False := by
  apply step h st 116692 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r521 h child

end UnitaryResearch.ComponentTable
