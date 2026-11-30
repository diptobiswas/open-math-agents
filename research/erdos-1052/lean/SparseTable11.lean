import SparseTable10

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r211 {n : ℕ} (h : TestFamily n) (st : State n [636452863,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 1111560602 31 [3,13,29,43] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r210 {n : ℕ} (h : TestFamily n) (st : State n [554410111,536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,536866807,16248703,1048573,524221] 554410112) : False := by
  apply step h st 988584231 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r209 {n : ℕ} (h : TestFamily n) (st : State n [536866807,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,16248703,1048573,524221,19423,223] 536866808) : False := by
  apply step h st 1002168115 30 [3,5,13,233] [554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r210 h child
  · subst p
    exact r211 h child

theorem r208 {n : ℕ} (h : TestFamily n) (st : State n [636452863,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,67108351,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2076923152 31 [3,5,17,43] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r207 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,536866807,116916223,16248703,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2591199044 32 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r206 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,536866807,116916223,16248703,524221,19423] 2147483648) : False := by
  apply step h st 2777379860 32 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r205 {n : ℕ} (h : TestFamily n) (st : State n [2147477503,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,536866807,116916223,16248703,524221,19423] 2147477504) : False := by
  apply step h st 2303288481 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r206 h child

theorem r204 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,536866807,116916223,1048573,524221,19423] 2147483648) : False := by
  apply step h st 2783885395 32 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r203 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,536866807,116916223,524221,19423] 2147483648) : False := by
  apply step h st 2999939606 32 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r202 {n : ℕ} (h : TestFamily n) (st : State n [2147477503,2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,536866807,116916223,524221,19423] 2147477504) : False := by
  apply step h st 2474565305 32 [] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r203 h child

theorem r201 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,536866807,116916223,1048573,524221,19423] 2079833984) : False := by
  apply step h st 2308321093 32 [3] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r202 h child
  · subst p
    exact r204 h child

theorem r200 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,636452863,536866807,116916223,16248703,1048573,524221] 2147483648) : False := by
  apply step h st 3348598757 32 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r199 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,636452863,536866807,116916223,16248703,524221] 2147483648) : False := by
  apply step h st 3666196752 32 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r198 {n : ℕ} (h : TestFamily n) (st : State n [2147477503,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,636452863,536866807,116916223,16248703,524221] 2147477504) : False := by
  apply step h st 2976532967 32 [3] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r199 h child

theorem r197 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,636452863,536866807,116916223,1048573,524221] 2147483648) : False := by
  apply step h st 3677540842 32 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r196 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2147477503,2079833983,636452863,536866807,116916223,524221] 2147483648) : False := by
  apply step h st 4064203097 32 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r195 {n : ℕ} (h : TestFamily n) (st : State n [2147477503,2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147477503,2079833983,636452863,536866807,116916223,524221] 2147477504) : False := by
  apply step h st 3268926083 32 [3] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r196 h child

theorem r194 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,636452863,536866807,116916223,1048573,524221] 2079833984) : False := by
  apply step h st 2984942960 32 [3] [2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r195 h child
  · subst p
    exact r197 h child

theorem r193 {n : ℕ} (h : TestFamily n) (st : State n [636452863,536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,536866807,116916223,16248703,1048573,524221] 636452864) : False := by
  apply step h st 2739236324 32 [3,5,17,29,43] [2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r194 h child
  · subst p
    exact r198 h child
  · subst p
    exact r200 h child

theorem r192 {n : ℕ} (h : TestFamily n) (st : State n [536866807,116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [536866807,116916223,16248703,1048573,524221,19423] 536866808) : False := by
  apply step h st 2158588152 32 [3,5,17,29,43,233] [636452863,2079833983,2147477503,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r193 h child
  · subst p
    exact r201 h child
  · subst p
    exact r205 h child
  · subst p
    exact r207 h child

theorem r191 {n : ℕ} (h : TestFamily n) (st : State n [116916223,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,16248703,1048573,524221,19423] 116916224) : False := by
  apply step h st 1725083810 31 [3,5,7,13,17,31,43,233,2239] [536866807,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r192 h child
  · subst p
    exact r208 h child

theorem r190 {n : ℕ} (h : TestFamily n) (st : State n [67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,16248703,1048573,524221,19423,223] 67108352) : False := by
  apply step h st 897462417 30 [3,5,7,13,17,31,233,2239] [116916223,536866807,554410111,636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r191 h child
  · subst p
    exact r209 h child
  · subst p
    exact r212 h child
  · subst p
    exact r213 h child

theorem r189 {n : ℕ} (h : TestFamily n) (st : State n [16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,1048573,524221,131071,19423,223] 16248704) : False := by
  apply step h st 488858315 29 [3,5,7,11,13,17,29,31,71,97,1447,2239,2693] [67108351,116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r190 h child
  · subst p
    exact r214 h child

theorem r188 {n : ℕ} (h : TestFamily n) (st : State n [8662657,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,1048573,524221,131071,126943] 8662658) : False := by
  exact too_heavy h st (by decide +kernel)

end UnitaryResearch.SparseTable
