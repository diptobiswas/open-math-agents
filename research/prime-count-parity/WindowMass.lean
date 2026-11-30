import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace PrimeWindowMass

/-- Summing fixed-width increments leaves precisely the upper boundary terms. -/
theorem boundary (F : ℕ → ℕ) (mono : Monotone F) (zero : F 0 = 0)
    {w X : ℕ} (fits : w ≤ X) :
    (∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))) =
      ∑ j ∈ Finset.range w, F (X-w+j+1) := by
  have low : (∑ m ∈ Finset.range X, F (m+1-w)) =
      ∑ j ∈ Finset.range (X-w), F (j+1) := by
    conv_lhs => rw [← Nat.add_sub_of_le fits,Finset.sum_range_add]
    have first : (∑ i ∈ Finset.range w, F (i+1-w)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have lt := Finset.mem_range.mp hi
      simpa only [show i+1-w=0 by omega] using zero
    rw [first,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega
  have sum : (∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))) +
      (∑ m ∈ Finset.range X, F (m+1-w)) = ∑ m ∈ Finset.range X, F (m+1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => Nat.sub_add_cancel (mono (Nat.sub_le _ _))
  rw [low] at sum
  have upper := Finset.sum_range_add (fun i => F (i+1)) (X-w) w
  rw [Nat.sub_add_cancel fits] at upper
  omega

/-- A two-sided estimate for the mass of even-indexed primes in the windows. -/
theorem bounds {X w : ℕ} (fits : w≤X) :
    let F := fun m => Nat.count Nat.Prime m / 2
    let M := ∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))
    w * F (X-w) ≤ M ∧ M ≤ w * F X := by
  dsimp only
  let F := fun m => Nat.count Nat.Prime m / 2
  have mono : Monotone F := fun _ _ h => Nat.div_le_div_right (Nat.count_monotone Nat.Prime h)
  have zero : F 0=0 := by simp [F]
  change _ ≤ (∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))) ∧ _
  rw [boundary F mono zero fits]
  constructor
  · calc
      _ = ∑ _ ∈ Finset.range w, F (X-w) := by simp [F]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mono (by omega)
  · calc
      _ ≤ ∑ _ ∈ Finset.range w, F X := Finset.sum_le_sum fun j hj =>
        mono (by have h := Finset.mem_range.mp hj; omega)
      _ = _ := by simp [F]


/-- The boundary error in replacing the average by the terminal even-prime
count is at most the square of the window length. -/
theorem discrepancy {X w : ℕ} (fits : w≤X) :
    let F := fun m => Nat.count Nat.Prime m / 2
    let M := ∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))
    w * F X ≤ M + w^2 := by
  let F := fun m => Nat.count Nat.Prime m / 2
  have lip (u k : ℕ) : Nat.count Nat.Prime (u+k) ≤ Nat.count Nat.Prime u+k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.count_succ]
      split <;> omega
  have close : F X ≤ F (X-w)+w := by
    have d := lip (X-w) w
    rw [Nat.sub_add_cancel fits] at d
    dsimp [F]; omega
  have b := (bounds fits).1
  have upper := Nat.mul_le_mul_left w close
  rw [Nat.mul_add] at upper
  change w*F X ≤ (∑ m ∈ Finset.range X, (F (m+1)-F (m+1-w))) + w^2
  calc
    _ ≤ w*F (X-w)+w*w := upper
    _ ≤ _ := by simpa only [pow_two] using Nat.add_le_add_right b (w*w)

end PrimeWindowMass
#print axioms PrimeWindowMass.bounds
#print axioms PrimeWindowMass.discrepancy
