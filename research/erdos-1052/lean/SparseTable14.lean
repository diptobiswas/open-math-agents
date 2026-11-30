import SparseTable13

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r139 {n : ℕ} (h : TestFamily n) (st : State n [4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,2147483647,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 7241545034 33 [3,5,9241] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r140 h child

theorem r138 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,233803903,33554167,16777183,155383,126943] 2147483648) : False := by
  apply step h st 6530940037 33 [3,5,9241] [4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r139 h child
  · subst p
    exact r141 h child

theorem r137 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,233803903,16777183,126943] 5091590144) : False := by
  apply step h st 7830826875 33 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r136 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,1073733343,233803903,16777183] 5091590144) : False := by
  apply step h st 9047420932 34 [5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r135 {n : ℕ} (h : TestFamily n) (st : State n [4159668223,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,1073733343,233803903,16777183,155383] 4159668224) : False := by
  apply step h st 8028422443 33 [3,5] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r136 h child

theorem r134 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,1073733343,233803903,16777183,126943] 5091590144) : False := by
  apply step h st 12101548886 34 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r133 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,2147483647,1073733343,233803903,16777183] 5091590144) : False := by
  apply step h st 14790970987 34 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r132 {n : ℕ} (h : TestFamily n) (st : State n [4159668223,2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,2147483647,1073733343,233803903,16777183,155383] 4159668224) : False := by
  apply step h st 12518158036 34 [3,5,7,17,9241] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r133 h child

theorem r131 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,233803903,16777183,155383,126943] 2147483648) : False := by
  apply step h st 10536387031 34 [3,5,7,17,9241] [4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r132 h child
  · subst p
    exact r134 h child

theorem r130 {n : ℕ} (h : TestFamily n) (st : State n [1073733343,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,233803903,16777183,155383,126943] 1073733344) : False := by
  apply step h st 7055710514 33 [3,5,17,47] [2147483647,4159668223,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r131 h child
  · subst p
    exact r135 h child
  · subst p
    exact r137 h child

theorem r129 {n : ℕ} (h : TestFamily n) (st : State n [259979263,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,233803903,33554167,16777183,155383] 259979264) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r128 {n : ℕ} (h : TestFamily n) (st : State n [233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,16777183,155383,126943] 233803904) : False := by
  apply step h st 4801857655 33 [3,5,17,37,47,233] [259979263,1073733343,2147483647,4159668223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r129 h child
  · subst p
    exact r130 h child
  · subst p
    exact r138 h child
  · subst p
    exact r142 h child

theorem r127 {n : ℕ} (h : TestFamily n) (st : State n [116916223,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,16777183,155383,126943,8191] 116916224) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r126 {n : ℕ} (h : TestFamily n) (st : State n [33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,16777183,155383,126943,8191,223] 33554168) : False := by
  apply step h st 2224500211 32 [3,5,7,11,13,17,19,23,31,37,59,233,3041] [116916223,233803903,259979263,1073733343,1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq | eq
  · subst p
    exact r127 h child
  · subst p
    exact r128 h child
  · subst p
    exact r144 h child
  · subst p
    exact r155 h child
  · subst p
    exact r159 h child
  · subst p
    exact r161 h child

theorem r125 {n : ℕ} (h : TestFamily n) (st : State n [16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,4194271,155383,126943,8191,223] 16777184) : False := by
  apply step h st 432488725 29 [3,5,7,11,19,23,31,37,59,229,3041] [33554167,116916223,233803903,259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r126 h child
  · subst p
    exact r162 h child
  · subst p
    exact r164 h child
  · subst p
    exact r166 h child

theorem r124 {n : ℕ} (h : TestFamily n) (st : State n [233803903,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,16248703,4194271,524287,155383] 233803904) : False := by
  apply step h st 454848430 29 [3,7,37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r123 {n : ℕ} (h : TestFamily n) (st : State n [116916223,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16248703,4194271,524287,155383,8191] 116916224) : False := by
  apply step h st 603695225 30 [3,5,7,37,229,233,2239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r122 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,33554167,16248703,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 3759120508 32 [3,5,13,107] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r121 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,33554167,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 4178712902 32 [3,5,13,107] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r120 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,33554167,524287,155383,8191,223] 2079833984) : False := by
  apply step h st 3352043494 32 [3,5] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r121 h child

theorem r119 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,33554167,16248703,524287,8191] 2147483648) : False := by
  apply step h st 4116826460 32 [7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r118 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1108813087,33554167,524287,8191] 2147483648) : False := by
  apply step h st 4698032202 33 [3,5,7,59,9241,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r117 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1108813087,33554167,524287,8191] 2079833984) : False := by
  apply step h st 3616316564 32 [3,7] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r118 h child

theorem r116 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,33554167,16248703,524287,8191] 1108813088) : False := by
  apply step h st 3216800814 32 [3,7] [2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r117 h child
  · subst p
    exact r119 h child

end UnitaryResearch.SparseTable
