import SparseTable09

/-! Generated finite certificate rows for the sparse-support theorem. -/
namespace UnitaryResearch.SparseTable
open UnitaryResearch.SparseState UnitaryResearch.SparseTransitions UnitaryResearch.SparseRules
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem r235 {n : ℕ} (h : TestFamily n) (st : State n [4194271,1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,1048573,262111,126943,19423,223] 4194272) : False := by
  apply step h st 9073161 24 [3,7,17,47,137] [8662657]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r236 h child

theorem r234 {n : ℕ} (h : TestFamily n) (st : State n [1048573,524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [1048573,262111,131071,126943,19423,223] 1048574) : False := by
  apply step h st 7992555 23 [3,5,7,11,13,17] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r235 h child

theorem r233 {n : ℕ} (h : TestFamily n) (st : State n [524287,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [524287,262111,131071,126943,19423,223] 524288) : False := by
  apply step h st 5413563 23 [3,5,7,11,13,211] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r234 h child
  · subst p
    exact r237 h child

theorem r232 {n : ℕ} (h : TestFamily n) (st : State n [4194271,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524221,126943,19423,223] 4194272) : False := by
  apply step h st 5152972 23 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r231 {n : ℕ} (h : TestFamily n) (st : State n [8662657,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,524287,524221,131071,126943] 8662658) : False := by
  apply step h st 15013224 24 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r230 {n : ℕ} (h : TestFamily n) (st : State n [16777183,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,4194271,524221,126943,19423,223] 16777184) : False := by
  apply step h st 21335493 25 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r229 {n : ℕ} (h : TestFamily n) (st : State n [16777183,16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,4194271,524221,19423,223] 16777184) : False := by
  apply step h st 23242953 25 [3] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r228 {n : ℕ} (h : TestFamily n) (st : State n [16248703,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,4194271,524287,524221,19423,223] 16248704) : False := by
  apply step h st 21390790 25 [3,1447] [16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r229 h child

theorem r227 {n : ℕ} (h : TestFamily n) (st : State n [17325313,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,4194271,524287,524221,126943] 17325314) : False := by
  apply step h st 21999718 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r226 {n : ℕ} (h : TestFamily n) (st : State n [17325313,16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,4194271,524221,126943] 17325314) : False := by
  apply step h st 24273231 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r225 {n : ℕ} (h : TestFamily n) (st : State n [16777183,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,8662657,4194271,524221,126943] 16777184) : False := by
  apply step h st 22065103 25 [3] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r226 h child

theorem r224 {n : ℕ} (h : TestFamily n) (st : State n [17325313,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16248703,4194271,524287,524221] 17325314) : False := by
  apply step h st 24355093 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r223 {n : ℕ} (h : TestFamily n) (st : State n [17325313,16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [17325313,16777183,16248703,4194271,524221] 17325314) : False := by
  apply step h st 27172664 25 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r222 {n : ℕ} (h : TestFamily n) (st : State n [16777183,16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16777183,16248703,8662657,4194271,524221] 16777184) : False := by
  apply step h st 24435254 25 [3] [17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r223 h child

theorem r221 {n : ℕ} (h : TestFamily n) (st : State n [16248703,8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [16248703,8662657,4194271,524287,524221] 16248704) : False := by
  apply step h st 22132727 25 [3,1447] [16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq
  · subst p
    exact r222 h child
  · subst p
    exact r224 h child

theorem r220 {n : ℕ} (h : TestFamily n) (st : State n [8662657,4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [8662657,4194271,524287,524221,126943] 8662658) : False := by
  apply step h st 20170271 25 [3,1447] [16248703,16777183,17325313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r221 h child
  · subst p
    exact r225 h child
  · subst p
    exact r227 h child

theorem r219 {n : ℕ} (h : TestFamily n) (st : State n [4194271,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [4194271,524287,524221,126943,19423,223] 4194272) : False := by
  apply step h st 19764583 25 [3,5,7,17,47,1447] [8662657,16248703,16777183]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with eq | eq | eq
  · subst p
    exact r220 h child
  · subst p
    exact r228 h child
  · subst p
    exact r230 h child

theorem r218 {n : ℕ} (h : TestFamily n) (st : State n [116916223,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,1048573,524221,131071,126943,19423] 116916224) : False := by
  apply step h st 186655185 28 [3,5,7,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r217 {n : ℕ} (h : TestFamily n) (st : State n [116916223,67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,67108351,1048573,524221,126943,19423] 116916224) : False := by
  apply step h st 225930357 28 [3,5,7,13,31] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r216 {n : ℕ} (h : TestFamily n) (st : State n [67108351,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [67108351,1048573,524221,126943,19423,223] 67108352) : False := by
  apply step h st 201583905 28 [3,5,7,13,31] [116916223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r217 h child

theorem r215 {n : ℕ} (h : TestFamily n) (st : State n [636452863,116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,116916223,16248703,1048573,524221,131071] 636452864) : False := by
  apply step h st 707808683 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r214 {n : ℕ} (h : TestFamily n) (st : State n [116916223,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [116916223,16248703,1048573,524221,131071,19423] 116916224) : False := by
  apply step h st 661808259 30 [3,5,7,11,13,17,233,2239] [636452863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact r215 h child

theorem r213 {n : ℕ} (h : TestFamily n) (st : State n [636452863,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [636452863,67108351,16248703,1048573,524221,223] 636452864) : False := by
  apply step h st 984201333 30 [3,13] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r212 {n : ℕ} (h : TestFamily n) (st : State n [554410111,67108351,16248703,1048573,524287,524221,262111,131071,126943,19423,8191,3967,607,223,31,19,7,5,3] [554410111,67108351,16248703,1048573,524221] 554410112) : False := by
  apply step h st 873671708 30 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.SparseTable
