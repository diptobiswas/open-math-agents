import OMAStatements.S_oeis_a288760
import Mathlib.Tactic

namespace ReachableHeights
open OMA.S_oeis_a288760

def depthDen : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * depthDen n * depthDen n

def Box (p d : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ p ∧ x.den ≤ d

private theorem mkBound (z : ℤ) {d : ℕ} (hd : d ≠ 0) : Box z.natAbs d (mkRat z d) := by
  unfold Box
  rw [Rat.num_mkRat, Rat.den_mkRat, if_neg hd, if_neg hd]
  exact ⟨Int.natAbs_ediv_le_natAbs _ _, Nat.div_le_self _ _⟩

private theorem prodBound (x y : ℚ) :
    Box (x.num.natAbs * y.num.natAbs) (x.den * y.den) (x*y) := by
  rw [Rat.mul_def']
  simpa only [Int.natAbs_mul] using mkBound (x.num*y.num) (Nat.mul_ne_zero x.den_nz y.den_nz)

private theorem boxStep {d : ℕ} (hd : 0 < d) {x y : ℚ}
    (hx : Box (2*d) d x) (hy : Box (2*d) d y) {z : ℚ}
    (hm : z ∈ ({x+y,x-y,x*y,x/y} : Finset ℚ)) : Box (2*(2*d*d)) (2*d*d) z := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have h₁ := Nat.mul_le_mul hx₁ hy₂
  have h₂ := Nat.mul_le_mul hy₁ hx₂
  have h₃ := Nat.mul_le_mul hx₂ hy₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · rw [Rat.add_def']
    have h := mkBound (x.num*y.den+y.num*x.den) (Nat.mul_ne_zero x.den_nz y.den_nz)
    have h' := Int.natAbs_add_le (x.num*y.den) (y.num*x.den)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h'
    exact ⟨h.1.trans (by nlinarith),h.2.trans (by nlinarith)⟩
  · rw [Rat.sub_def']
    have h := mkBound (x.num*y.den-y.num*x.den) (Nat.mul_ne_zero x.den_nz y.den_nz)
    have h' := Int.natAbs_sub_le (x.num*y.den) (y.num*x.den)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h'
    exact ⟨h.1.trans (by nlinarith),h.2.trans (by nlinarith)⟩
  · have h := prodBound x y
    have h' := Nat.mul_le_mul hx₁ hy₁
    exact ⟨h.1.trans (by nlinarith),h.2.trans (by nlinarith)⟩
  · by_cases hz : y = 0
    · subst y
      simp [Box]
      nlinarith
    have hn : y.num ≠ 0 := fun h => hz (Rat.zero_of_num_zero h)
    have hy' : (y⁻¹).num.natAbs ≤ y.den := by
      rw [Rat.num_inv, Int.natAbs_mul,Int.natAbs_natCast]
      rcases le_total 0 y.num with h|h
      · rw [Int.sign_eq_one_of_pos (by omega : 0 < y.num)]
        simp
      · rw [Int.sign_eq_neg_one_of_neg (by omega : y.num < 0)]
        simp
    have h := prodBound x y⁻¹
    rw [Rat.den_inv_of_ne_zero hz] at h
    exact ⟨h.1.trans ((Nat.mul_le_mul hx₁ (hy'.trans hy₂)).trans (by nlinarith)),
      h.2.trans ((Nat.mul_le_mul hx₂ hy₁).trans (by nlinarith))⟩

private lemma firstRound : S 1 = {0,1,2} := by decide +kernel

private theorem depthPos (n : ℕ) : 0 < depthDen n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [depthDen]; positivity

theorem allHeights (n : ℕ) : ∀ z ∈ S (n+1), Box (2*depthDen n) (depthDen n) z := by
  induction n with
  | zero =>
    change ∀ z ∈ S 1, z.num.natAbs ≤ 2 ∧ z.den ≤ 1
    rw [firstRound]
    decide +kernel
  | succ n ih =>
    intro z hz
    rw [S] at hz
    obtain ⟨hz',_⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨x,y⟩,hxy,hz⟩ := Finset.mem_biUnion.mp hz'
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact boxStep (depthPos n) (ih x hx) (ih y hy) hz

theorem sixthBound (x : ℚ) (hx : x ∈ S 6) :
    x.num.natAbs ≤ 4294967296 ∧ x.den ≤ 2147483648 := allHeights 5 x hx

private theorem nextMem {n : ℕ} {x y z : ℚ} (hx : x ∈ S n) (hy : y ∈ S n)
    (hz : 0 ≤ z) (hop : z ∈ ({x+y,x-y,x*y,x/y} : Finset ℚ)) : z ∈ S (n+1) := by
  rw [S]
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hop⟩,hz⟩

theorem extremizers (n : ℕ) :
    ((2 * depthDen n : ℕ) : ℚ) ∈ S (n+1) ∧
    ((depthDen n : ℚ)⁻¹) ∈ S (n+1) := by
  induction n with
  | zero => norm_num [firstRound,depthDen]
  | succ n ih =>
    let d : ℚ := depthDen n
    have hd : 0 < d := by dsimp [d]; exact_mod_cast depthPos n
    have hmax : 2*d ∈ S (n+1) := by simpa [d] using ih.1
    have hmin : d⁻¹ ∈ S (n+1) := ih.2
    constructor
    · have h := nextMem hmax hmax (mul_nonneg (by positivity) (by positivity))
        (by simp : (2*d)*(2*d) ∈ ({2*d+2*d,2*d-2*d,(2*d)*(2*d),(2*d)/(2*d)} : Finset ℚ))
      convert h using 1
      push_cast [depthDen,d]
      ring
    · have h := nextMem hmin hmax (div_nonneg (by positivity) (by positivity))
        (by simp : d⁻¹ / (2*d) ∈ ({d⁻¹+2*d,d⁻¹-2*d,d⁻¹*(2*d),d⁻¹/(2*d)} : Finset ℚ))
      convert h using 1
      push_cast [depthDen,d]
      field_simp

/-- Exact encoding for positive members of round six, with a separate flag for zero. -/
def packed (x : ℚ) : ℕ := (x.den - 1)*4294967296 + (x.num.natAbs - 1)

theorem packed_in_range {x : ℚ} (hx : x ∈ S 6) : packed x < 2^64 := by
  obtain ⟨hp,hq⟩ := sixthBound x hx
  unfold packed
  omega

theorem packed_injective {x y : ℚ} (hx : x ∈ S 6) (hy : y ∈ S 6)
    (hxp : 0 < x) (hyp : 0 < y) (h : packed x = packed y) : x = y := by
  have hx₁ := (sixthBound x hx).1
  have hy₁ := (sixthBound y hy).1
  have hx₂ := x.den_pos
  have hy₂ := y.den_pos
  have hx₃ := Rat.num_nonneg.mpr hxp.le
  have hy₃ := Rat.num_nonneg.mpr hyp.le
  have hx₄ : x.num ≠ 0 := fun a => hxp.ne' (Rat.zero_of_num_zero a)
  have hy₄ : y.num ≠ 0 := fun a => hyp.ne' (Rat.zero_of_num_zero a)
  unfold packed at h
  apply Rat.ext <;> omega

#print axioms ReachableHeights.packed_injective
#print axioms ReachableHeights.packed_in_range
#print axioms ReachableHeights.extremizers
#print axioms ReachableHeights.sixthBound
end ReachableHeights
