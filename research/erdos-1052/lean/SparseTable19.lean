import SparseTable18

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r19 {n : ℕ} (h : TestFamily n) (st : State n [1279,823,103,13,7,5,3] [1279,823] 1280) : False := by
  apply step h st 2081 12 [5,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r18 {n : ℕ} (h : TestFamily n) (st : State n [823,103,13,7,5,3] [823,5] 824) : False := by
  apply step h st 1730 11 [3,5] [1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r19 h child

theorem r17 {n : ℕ} (h : TestFamily n) (st : State n [127,103,13,7,5,3] [127,103,5] 128) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r16 {n : ℕ} (h : TestFamily n) (st : State n [103,13,7,5,3] [103,5] 104) : False := by
  apply step h st 1370 11 [3,5,7,11] [127,823,1279]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r17 h child
  · subst p
    exact r18 h child
  · subst p
    exact r20 h child

theorem r15 {n : ℕ} (h : TestFamily n) (st : State n [2053,79,13,7,5,3] [2053] 2054) : False := by
  apply step h st 2462 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r14 {n : ℕ} (h : TestFamily n) (st : State n [1663,79,13,7,5,3] [1663,79] 1664) : False := by
  apply step h st 3443 12 [5,7,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r13 {n : ℕ} (h : TestFamily n) (st : State n [8191,1663,631,79,13,7,5,3] [8191,1663,631] 8192) : False := by
  apply step h st 16165 14 [3,53] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r12 {n : ℕ} (h : TestFamily n) (st : State n [1663,631,79,13,7,5,3] [1663,631] 1664) : False := by
  apply step h st 10801 14 [3,5,7,23] [8191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r13 h child

theorem r11 {n : ℕ} (h : TestFamily n) (st : State n [631,79,13,7,5,3] [631,13] 632) : False := by
  apply step h st 5963 13 [3,7,13,23] [1663]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r12 h child

theorem r10 {n : ℕ} (h : TestFamily n) (st : State n [157,79,13,7,5,3] [157,13] 158) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r9 {n : ℕ} (h : TestFamily n) (st : State n [127,79,13,7,5,3] [127,79,13] 128) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r8 {n : ℕ} (h : TestFamily n) (st : State n [103,79,13,7,5,3] [103,79] 104) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r7 {n : ℕ} (h : TestFamily n) (st : State n [79,13,7,5,3] [79,13] 80) : False := by
  apply step h st 2736 12 [3,5,7,23] [103,127,157,631,1663,2053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq | eq
  · subst p
    exact r8 h child
  · subst p
    exact r9 h child
  · subst p
    exact r10 h child
  · subst p
    exact r11 h child
  · subst p
    exact r14 h child
  · subst p
    exact r15 h child

theorem r6 {n : ℕ} (h : TestFamily n) (st : State n [31,13,7,5,3] [31,13,5] 32) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r5 {n : ℕ} (h : TestFamily n) (st : State n [19,13,7,5,3] [19,13] 20) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r4 {n : ℕ} (h : TestFamily n) (st : State n [13,7,5,3] [13,5] 14) : False := by
  apply step h st 517 10 [3,5,7,11] [19,31,79,103,127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq
  · subst p
    exact r5 h child
  · subst p
    exact r6 h child
  · subst p
    exact r7 h child
  · subst p
    exact r16 h child
  · subst p
    exact r21 h child

theorem r3 {n : ℕ} (h : TestFamily n) (st : State n [7,5,3] [7,5] 8) : False := by
  apply step h st 90 7 [3,5] [13,19,31,79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r4 h child
  · subst p
    exact r24 h child
  · subst p
    exact r387 h child
  · subst p
    exact r434 h child

theorem r2 {n : ℕ} (h : TestFamily n) (st : State n [5,3] [5] 6) : False := by
  apply step h st 28 5 [3] [7,19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r3 h child
  · subst p
    exact r435 h child

theorem r1 {n : ℕ} (h : TestFamily n) (st : State n [3] [3] 4) : False := by
  apply step h st 16 5 [3] [5,7,11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r2 h child
  · subst p
    exact r440 h child
  · subst p
    exact r474 h child

theorem r0 {n : ℕ} (h : TestFamily n) (st : State n [] [] 3) : False := by
  apply step h st 8 4 [] [3,7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r1 h child
  · subst p
    exact r475 h child

end UnitaryResearch.SparseTable
