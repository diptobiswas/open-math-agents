import ThreeAdic

/-! Exact divisibility constraints used by the finite abundancy calculation.
If a prime r occurs c times in 2n, it cannot divide more than c distinct numerator factors.
-/
namespace UnitaryResearch.SieveConstraints
open Finset

theorem shifted_component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2*n := by
  rw [← UnitaryResearch.unitary_product h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

theorem capacity {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (odd : r ≠ 2) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ p+1)).card ≤ n.factorization r := by
  let T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ r ∣ p+1)
  have h1 : r^T.card ∣ ∏ p ∈ T, (1+p^n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd _ _
    intro p hp
    obtain ⟨e,d⟩ := (Finset.mem_filter.mp hp).2
    simpa [e,add_comm] using d
  have h2 := Finset.prod_dvd_prod_of_subset T n.primeFactors (fun p => 1+p^n.factorization p)
    (Finset.filter_subset _ _)
  rw [UnitaryResearch.unitary_product h] at h2
  have n0 := h.2.ne'
  have v := (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ)≠0) n0)).mp (h1.trans h2)
  have r2 : ¬r ∣ 2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) n0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd r2, zero_add] using v

theorem oversized_shift {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (odd : r ≠ 2) (hp : p ∈ n.primeFactors) (simple : n.factorization p = 1) :
    ¬ r ^ (n.factorization r + 1) ∣ p + 1 := by
  intro bad
  have d := shifted_component_dvd h hp
  rw [simple,pow_one,add_comm] at d
  have n0 := h.2.ne'
  have count := (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ)≠0) n0)).mp (bad.trans d)
  have r2 : ¬r ∣ 2 := fun dd => odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp dd)
  rw [Nat.factorization_mul (by decide) n0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd r2,zero_add] at count
  omega

theorem even_if_two_mod_three {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors) (res : p % 3 = 2) : Even (n.factorization p) := by
  rcases Nat.even_or_odd (n.factorization p) with even | odd
  · exact even
  · have hit := (UnitaryResearch.three_hit p _ odd.pos.ne').mpr ⟨res, odd⟩
    exact (h3 ((Nat.prime_three.dvd_mul.mp (hit.trans (shifted_component_dvd h hp))).resolve_left (by decide))).elim

#print axioms capacity
#print axioms oversized_shift
#print axioms even_if_two_mod_three
end UnitaryResearch.SieveConstraints
