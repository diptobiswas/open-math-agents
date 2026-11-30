import OMAStatements.S_oeis_a180476
import Mathlib.NumberTheory.PrimesCongruentOne

namespace A180476
open OMA.S_oeis_a180476

/-- Every finite search horizon fails at arbitrarily large starting primes. -/
theorem arbitrarily_long_initial_failure (K B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ B < p ∧ ∀ j : ℕ, 0 < j → j ≤ K → ¬ Good p j := by
  let M := (6*K+1).factorial
  obtain ⟨p, hp, large, hmod⟩ := Nat.exists_prime_gt_modEq_one (max B 3) (k := M)
    (Nat.factorial_ne_zero _)
  refine ⟨p,hp,by omega,by omega,?_⟩
  intro j hj bound good
  have divisor : 1 + 6*j ∣ M :=
    Nat.dvd_factorial (by omega) (by omega)
  have h : 1+6*j ∣ p+6*j :=
    ((hmod.add_right (6*j)).dvd_iff divisor).mpr (dvd_refl _)
  exact Nat.not_prime_of_dvd_of_lt h (by omega) (by omega) good.1

end A180476
#print axioms A180476.arbitrarily_long_initial_failure
