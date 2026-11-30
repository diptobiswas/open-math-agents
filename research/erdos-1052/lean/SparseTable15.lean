import SparseTable14

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r115 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,16248703,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 4666810299 33 [3,5,13,59,107,9241,19379,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r114 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,2079833983,1073733343,524287,8191,223] 5091590144) : False := by
  apply step h st 5660708028 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r113 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1073733343,524287,155383,8191,223] 2147483648) : False := by
  apply step h st 5331411596 33 [3,5,13,59,107,9241,19379,33601] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r114 h child

theorem r112 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1073733343,524287,155383,8191,223] 2079833984) : False := by
  apply step h st 4164630092 32 [3,5,13,107] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r113 h child

theorem r111 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,16248703,524287,8191] 2147483648) : False := by
  apply step h st 5414260488 33 [3,7,59,9241,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r110 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,1108813087,1073733343,524287,8191] 2147483648) : False := by
  apply step h st 6466341349 33 [3,5,7,59,9241,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r109 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1108813087,1073733343,524287,8191] 2079833984) : False := by
  apply step h st 4761884405 33 [3,5,7,59,33601] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r110 h child

theorem r108 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,16248703,524287,8191] 1108813088) : False := by
  apply step h st 4092585779 32 [3,5,7] [2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r109 h child
  · subst p
    exact r111 h child

theorem r107 {n : ℕ} (h : TestFamily n) (st : State n [1073733343,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,16248703,524287,155383,8191,223] 1073733344) : False := by
  apply step h st 3701402809 32 [3,5,13] [1108813087,2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r108 h child
  · subst p
    exact r112 h child
  · subst p
    exact r115 h child

theorem r106 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,233803903,33554167,16248703,524287] 5091590144) : False := by
  apply step h st 17936656477 35 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r105 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,233803903,33554167,16248703,524287] 5091590144) : False := by
  apply step h st 50815715752 36 [3,5,7,17,31,281] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r104 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,233803903,33554167,16248703,524287,155383] 2147483648) : False := by
  apply step h st 31294893547 35 [3,5,7,17,59,9241] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r105 h child

theorem r103 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2079833983,233803903,33554167,524287] 5091590144) : False := by
  apply step h st 46710745591 36 [3,5,7,11,17,31,281] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r102 {n : ℕ} (h : TestFamily n) (st : State n [478830393343,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [478830393343,2147483647,2079833983,33554167,524287,155383] 478830393344) : False := by
  apply step h st 563986161529 40 [3,7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r101 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,2079833983,233803903,33554167,524287] 5091590144) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r100 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,2079833983,233803903,33554167,524287,155383] 2147483648) : False := by
  apply step h st 525315054628 39 [3,5,7,11,13,17,31,59,79,223,9241,20897] [5091590143,478830393343]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r101 h child
  · subst p
    exact r102 h child

theorem r99 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,233803903,33554167,524287,155383] 2079833984) : False := by
  apply step h st 28219024785 35 [3,5,7,11,17,59] [2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r100 h child
  · subst p
    exact r103 h child

theorem r98 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,233803903,16248703,524287] 5091590144) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r97 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,233803903,16248703,524287,155383] 2147483648) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r96 {n : ℕ} (h : TestFamily n) (st : State n [2079833983,1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2079833983,1073733343,233803903,524287,155383] 2079833984) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r95 {n : ℕ} (h : TestFamily n) (st : State n [1073733343,233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,233803903,16248703,524287,155383] 1073733344) : False := by
  apply step h st 307038576207 39 [3,5,7,17,31,47,59,223,20897] [2079833983,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r96 h child
  · subst p
    exact r97 h child
  · subst p
    exact r98 h child

theorem r94 {n : ℕ} (h : TestFamily n) (st : State n [233803903,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [233803903,33554167,16248703,524287,155383] 233803904) : False := by
  apply step h st 14330653949 34 [3,5,7,37,47,59,233] [1073733343,2079833983,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq
  · subst p
    exact r95 h child
  · subst p
    exact r99 h child
  · subst p
    exact r104 h child
  · subst p
    exact r106 h child

theorem r93 {n : ℕ} (h : TestFamily n) (st : State n [116916223,33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,33554167,16248703,524287,155383,8191] 116916224) : False := by
  exact too_heavy h st (by decide +kernel)

theorem r92 {n : ℕ} (h : TestFamily n) (st : State n [33554167,16248703,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [33554167,16248703,524287,155383,8191,223] 33554168) : False := by
  apply step h st 3045289916 32 [3,5,7,11,13,17,19,23,31,37,113,233,2239] [116916223,233803903,1073733343,1108813087,2079833983,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq | eq | eq | eq
  · subst p
    exact r93 h child
  · subst p
    exact r94 h child
  · subst p
    exact r107 h child
  · subst p
    exact r116 h child
  · subst p
    exact r120 h child
  · subst p
    exact r122 h child

end UnitaryResearch.SparseTable
