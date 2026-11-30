import SparseTable12

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r163 {n : ℕ} (h : TestFamily n) (st : State n [259979263,116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,116916223,16777183,4194271,155383,8191] 259979264) : False := by
  apply step h st 650523106 30 [3,5,7,37,233] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r162 {n : ℕ} (h : TestFamily n) (st : State n [116916223,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16777183,4194271,155383,126943,8191] 116916224) : False := by
  apply step h st 562547331 30 [3,5,7,19,37,229,233] [259979263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r163 h child

theorem r161 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,33554167,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 2675797842 32 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r160 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,33554167,16777183,126943,8191] 2147483648) : False := by
  apply step h st 2746733806 32 [7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r159 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,33554167,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2225485697 32 [3,5,7,17] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r160 h child

theorem r158 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,16777183,155383,126943,8191,223] 2147483648) : False := by
  apply step h st 3105785295 32 [3,5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r157 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,16777183,126943,8191] 2147483648) : False := by
  apply step h st 3269462743 32 [7] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r156 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,16777183,126943,8191] 1108813088) : False := by
  apply step h st 2612217268 32 [3,5,7,17] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r157 h child

theorem r155 {n : ℕ} (h : TestFamily n) (st : State n [1073733343,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,16777183,155383,126943,8191,223] 1073733344) : False := by
  apply step h st 2555381120 32 [3,5,13,17] [1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r156 h child
  · subst p
    exact r158 h child

theorem r154 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,259979263,33554167,16777183,8191,223] 5091590144) : False := by
  apply step h st 6706151822 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r153 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,259979263,33554167,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 6248904347 33 [3,5,13,9241,19379,33601] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r154 h child

theorem r152 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,259979263,33554167,16777183,8191] 2147483648) : False := by
  apply step h st 8086363541 33 [3,5,7,9241,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r151 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,259979263,33554167,16777183,8191] 1108813088) : False := by
  apply step h st 5727608844 33 [3,5,7,17,4021,33601] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r152 h child

theorem r150 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 7212294717 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r149 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,1073733343,259979263,16777183,8191,223] 5091590144) : False := by
  apply step h st 10269443157 34 [3,5,7,17] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r148 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1073733343,259979263,16777183,155383,8191,223] 2147483648) : False := by
  apply step h st 9234676043 34 [3,5,7,13,17,9241,19379,33601] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r149 h child

theorem r147 {n : ℕ} (h : TestFamily n) (st : State n [2147483647,1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [2147483647,1108813087,1073733343,259979263,16777183,8191] 2147483648) : False := by
  apply step h st 15277237291 34 [3,5,7,17,9241,33601] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r146 {n : ℕ} (h : TestFamily n) (st : State n [1108813087,1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1108813087,1073733343,259979263,16777183,8191] 1108813088) : False := by
  apply step h st 9253316417 34 [3,5,7,17,4021,33601] [2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r147 h child

theorem r145 {n : ℕ} (h : TestFamily n) (st : State n [1073733343,259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1073733343,259979263,16777183,155383,8191,223] 1073733344) : False := by
  apply step h st 6625707859 33 [3,5,13,17,4021,19379,33601] [1108813087,2147483647,5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r146 h child
  · subst p
    exact r148 h child
  · subst p
    exact r150 h child

theorem r144 {n : ℕ} (h : TestFamily n) (st : State n [259979263,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [259979263,33554167,16777183,155383,8191,223] 259979264) : False := by
  apply step h st 4781591467 33 [3,5,7,13,17,19,31,37,233,4021,19379,33601] [1073733343,1108813087,2147483647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r145 h child
  · subst p
    exact r151 h child
  · subst p
    exact r153 h child

theorem r143 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 5648048549 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r142 {n : ℕ} (h : TestFamily n) (st : State n [4159668223,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4159668223,233803903,33554167,16777183,155383] 4159668224) : False := by
  apply step h st 5233381661 33 [3,5] [5091590143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r143 h child

theorem r141 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,2147483647,233803903,33554167,16777183,126943] 5091590144) : False := by
  apply step h st 7100146163 33 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r140 {n : ℕ} (h : TestFamily n) (st : State n [5091590143,4159668223,2147483647,233803903,33554167,16777183,4194271,524287,155383,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [5091590143,4159668223,2147483647,233803903,33554167,16777183] 5091590144) : False := by
  apply step h st 7948055691 33 [5] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
