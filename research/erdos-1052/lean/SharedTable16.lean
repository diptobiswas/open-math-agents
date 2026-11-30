import SharedTable15

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.SharedTable
open UnitaryResearch.SharedRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r8 {n : ℕ} (h : High n) (st : State n [103,79,13,7,5,3] [103,79] 104) : False := by
  exact heavy h st (by decide +kernel)

theorem r7 {n : ℕ} (h : High n) (st : State n [79,13,7,5,3] [79,13] 80) : False := by
  apply step h st 2736 12 [89] [103,127,157,631,1663,2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r8 h child
  · subst p; exact r9 h child
  · subst p; exact r10 h child
  · subst p; exact r11 h child
  · subst p; exact r14 h child
  · subst p; exact r15 h child

theorem r6 {n : ℕ} (h : High n) (st : State n [31,13,7,5,3] [31,13,5] 32) : False := by
  exact heavy h st (by decide +kernel)

theorem r5 {n : ℕ} (h : High n) (st : State n [19,13,7,5,3] [19,13] 20) : False := by
  exact heavy h st (by decide +kernel)

theorem r4 {n : ℕ} (h : High n) (st : State n [13,7,5,3] [13,5] 14) : False := by
  apply step h st 517 10 [29] [19,31,79,103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r5 h child
  · subst p; exact r6 h child
  · subst p; exact r7 h child
  · subst p; exact r16 h child
  · subst p; exact r21 h child

theorem r3 {n : ℕ} (h : High n) (st : State n [7,5,3] [7,5] 8) : False := by
  apply step h st 90 7 [] [13,19,31,79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r4 h child
  · subst p; exact r24 h child
  · subst p; exact r401 h child
  · subst p; exact r677 h child

theorem r2 {n : ℕ} (h : High n) (st : State n [5,3] [5] 6) : False := by
  apply step h st 28 5 [] [7,19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r3 h child
  · subst p; exact r678 h child

theorem r1 {n : ℕ} (h : High n) (st : State n [3] [3] 4) : False := by
  apply step h st 16 5 [] [5,7,11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r2 h child
  · subst p; exact r683 h child
  · subst p; exact r1031 h child

theorem r0 {n : ℕ} (h : High n) (st : State n [] [] 3) : False := by
  apply step h st 8 4 [] [3,7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r1 h child
  · subst p; exact r1032 h child

end UnitaryResearch.SharedTable
