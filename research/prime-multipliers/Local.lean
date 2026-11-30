import Mathlib

namespace A180476

/-- The six linear forms in the starting prime are admissible for each multiplier. -/
theorem localPrimalityPattern (k r : ℕ) [Fact r.Prime] :
    let t : ZMod r := 6*k
    ∃ x : ZMod r, x ≠ 0 ∧ x+t ≠ 0 ∧ t*x+(x+t) ≠ 0 ∧ t*x-(x+t) ≠ 0 ∧
      t*(x+t)+x ≠ 0 ∧ t*(x+t)-x ≠ 0 := by
  let t : ZMod r := 6*k
  change ∃ x : ZMod r, x ≠ 0 ∧ x+t ≠ 0 ∧ t*x+(x+t) ≠ 0 ∧ t*x-(x+t) ≠ 0 ∧
      t*(x+t)+x ≠ 0 ∧ t*(x+t)-x ≠ 0
  by_cases tz : t=0
  · exact ⟨1,by simp [tz]⟩
  have two : (2 : ZMod r) ≠ 0 := by
    intro h
    exact tz (by dsimp [t]; rw [show (6 : ZMod r) = 2*3 by norm_num,h]; simp)
  have three : (3 : ZMod r) ≠ 0 := by
    intro h
    exact tz (by dsimp [t]; rw [show (6 : ZMod r) = 2*3 by norm_num,h]; simp)
  by_cases tp : t=1
  · refine ⟨1,?_⟩
    rw [tp]
    norm_num [two,three]
  by_cases tm : t= -1
  · refine ⟨-1,?_⟩
    rw [tm]
    norm_num [two,three]
  let x := -t/2
  have xn : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr tz) two
  have shift : x+t= -x := by dsimp [x]; field_simp; ring
  have minus : t-1 ≠ 0 := sub_ne_zero.mpr tp
  have plus : t+1 ≠ 0 := by exact fun h => tm (eq_neg_of_add_eq_zero_left h)
  refine ⟨x,xn,?_,?_,?_,?_,?_⟩ <;> rw [shift]
  · exact neg_ne_zero.mpr xn
  · convert mul_ne_zero minus xn using 1; ring
  · convert mul_ne_zero plus xn using 1; ring
  · convert neg_ne_zero.mpr (mul_ne_zero minus xn) using 1; ring
  · convert neg_ne_zero.mpr (mul_ne_zero plus xn) using 1; ring

end A180476
#print axioms A180476.localPrimalityPattern
