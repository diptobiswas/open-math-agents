import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.Multiplicity

/-! Exact three-adic constraints on the prime-power components of unitary perfect numbers. -/

namespace UnitaryResearch
open OMA.R_Erdos1052_erdos_1052_R1

theorem unitary_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  obtain ⟨pos, eq⟩ := sum_udiv_of_isUnitaryPerfect h
  rwa [sum_udiv_eq_prod pos.ne'] at eq

theorem three_hit (p e : ℕ) (he : e ≠ 0) :
    3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e := by
  have sq (hp : p % 3 = 2) : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
    rw [Nat.pow_mod, hx, one_pow]; decide
  constructor
  · intro hd
    have hr : p ^ e % 3 = 2 := by omega
    have h0 : p % 3 ≠ 0 := by
      intro hz
      rw [Nat.pow_mod, hz, zero_pow he] at hr
      contradiction
    have h1 : p % 3 ≠ 1 := fun hp => by rw [one _ _ hp] at hr; contradiction
    have hp : p % 3 = 2 := by omega
    refine ⟨hp, ?_⟩
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ho
    · rw [hk, ← two_mul, pow_mul, one _ _ (sq hp)] at hr
      contradiction
    · exact ho
  · rintro ⟨hp, k, hk⟩
    have hr : p ^ e % 3 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, one _ _ (sq hp), hp]
    omega

theorem three_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 =
      ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
        ((p + 1).factorization 3 + (n.factorization p).factorization 3) := by
  have hprod := congrArg (fun m : ℕ => m.factorization 3) (unitary_product hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
    (2 * n).factorization 3 at hprod
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at hprod
  have hz : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [hz, zero_add] at hprod
  rw [← hprod, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with hit
  · have lt := padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide)
      (by have := hit.1; omega) (by have := hit.1; omega) hit.2
    simpa only [one_pow, Nat.factorization_def _ Nat.prime_three, add_comm 1] using lt
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hit ((three_hit p _ he.ne').mp hd))


private theorem pow_two_mod_three (k : ℕ) :
    2 ^ k % 3 = if Even k then 1 else 2 := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos (show Even (j+j) from ⟨j,rfl⟩), ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  · rw [if_neg (by simp), pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

/-- After removing the component 3 and one component x congruent to 2 modulo 3,
the product identity determines x modulo 9 solely from the number of remaining components. -/
theorem residue_of_single_three (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : x % 3 = 2) (hu : ∀ i ∈ S, ¬ 3 ∣ f i)
    (h : 4 * (1 + x) * (∏ i ∈ S, (1 + f i)) = 6 * x * (∏ i ∈ S, f i)) :
    (∀ i ∈ S, f i % 3 = 1) ∧ x % 9 = if Even S.card then 2 else 5 := by
  obtain ⟨t, ht⟩ : 3 ∣ 1 + x := by omega
  have heq : 4 * t * (∏ i ∈ S, (1 + f i)) = 2 * x * (∏ i ∈ S, f i) := by
    rw [ht] at h
    nlinarith only [h]
  have hd : ¬ 3 ∣ 2 * x * (∏ i ∈ S, f i) := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
    · rcases Nat.prime_three.dvd_mul.mp hd with hd | hd <;> omega
    · exact Nat.prime_three.prime.not_dvd_finsetProd hu hd
  have hf (i) (hi : i ∈ S) : f i % 3 = 1 := by
    have h0 := hu i hi
    have h2 : ¬ 3 ∣ 1 + f i := by
      intro hx
      apply hd
      rw [← heq]
      exact dvd_mul_of_dvd_right (hx.trans (Finset.dvd_prod_of_mem (fun i => 1 + f i) hi)) _
    omega
  refine ⟨hf, ?_⟩
  have hp : (∏ i ∈ S, f i) ≡ 1 [MOD 3] := Nat.ModEq.prod_one hf
  have hp' : (∏ i ∈ S, (1 + f i)) ≡ 2 ^ S.card [MOD 3] := by
    simpa using (Nat.ModEq.prod (s := S) (g := fun _ => 2) (f := fun i => 1 + f i)
      (fun i hi => (show (1 + f i) % 3 = 2 % 3 by have := hf i hi; omega)))
  have hl := (Nat.ModEq.refl (4 * t) (n := 3)).mul hp'
  have hr := (Nat.ModEq.refl (2 * x) (n := 3)).mul hp
  rw [heq] at hl
  have hv := hl.symm.trans hr
  change (4 * t * 2 ^ S.card) % 3 = (2 * x * 1) % 3 at hv
  rw [Nat.mul_mod (4*t), pow_two_mod_three] at hv
  split_ifs at hv ⊢ <;> omega


/-- If exactly one factor of 3 divides n, a unique prime-power component is 2 modulo 3.
Its residue modulo 9 is determined by the parity of the full number of distinct primes of n. -/
theorem single_three_classification {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) :
    ∃! q : ℕ, q ∈ n.primeFactors ∧ q ^ n.factorization q % 3 = 2 ∧
      q ^ n.factorization q % 9 = (if Even n.primeFactors.card then 2 else 5) ∧
      ∀ p ∈ n.primeFactors, p ≠ 3 → p ≠ q → p ^ n.factorization p % 3 = 1 := by
  classical
  let f (p : ℕ) := p ^ n.factorization p
  have pos := hn.2.ne'
  have hmem : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h3]; decide
  have f3 : f 3 = 3 := by simp [f, h3]
  have prod := unitary_product hn
  change (∏ p ∈ n.primeFactors, (1 + f p)) = 2 * n at prod
  have hdiv : 3 ∣ ∏ p ∈ n.primeFactors, (1 + f p) := by
    rw [prod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hmem) _
  obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hdiv
  have hx : f q % 3 = 2 := by omega
  have hne : q ≠ 3 := by rintro rfl; rw [f3] at hx; contradiction
  let T := n.primeFactors.erase 3
  have hqt : q ∈ T := Finset.mem_erase.mpr ⟨hne,hq⟩
  let S := T.erase q
  have split (g : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, g p) = (∏ p ∈ S, g p) * g q * g 3 := by
    rw [Finset.prod_erase_mul T g hqt, Finset.prod_erase_mul n.primeFactors g hmem]
  have dprod : (∏ p ∈ n.primeFactors, f p) = n := (Nat.prod_primeFactors_pow_factorization pos).symm
  rw [split (fun p => 1 + f p)] at prod
  rw [split f] at dprod
  rw [← dprod, f3] at prod
  have hu (p) (hp : p ∈ S) : ¬ 3 ∣ f p := by
    have hp' := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
    intro hd
    have hpd := Nat.prime_three.dvd_of_dvd_pow hd
    exact hp'.1 (((Nat.prime_of_mem_primeFactors hp'.2).eq_one_or_self_of_dvd _ hpd).resolve_left (by decide)).symm
  have hr := residue_of_single_three S f (f q) hx hu (by nlinarith only [prod])
  have card : n.primeFactors.card = S.card + 2 := by
    have h1 := Finset.card_erase_add_one hmem
    have h2 := Finset.card_erase_add_one hqt
    change T.card + 1 = _ at h1
    change S.card + 1 = _ at h2
    omega
  have remaining (p) (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hpq : p ≠ q) :
      f p % 3 = 1 := hr.1 p (Finset.mem_erase.mpr ⟨hpq, Finset.mem_erase.mpr ⟨hp3,hp⟩⟩)
  refine ⟨q, ⟨hq, hx, ?_, remaining⟩, ?_⟩
  · have hev : Even n.primeFactors.card ↔ Even S.card := by
      simp only [Nat.even_iff] at *
      omega
    simpa only [hev] using hr.2
  · rintro y ⟨hy, hyx, _, _⟩
    by_contra hyq
    by_cases hy3 : y = 3
    · subst y
      change f 3 % 3 = 2 at hyx
      rw [f3] at hyx
      contradiction
    · have hy1 := remaining y hy hy3 hyq
      change f y % 3 = 2 at hyx
      omega

#print axioms single_three_classification
#print axioms three_balance
#print axioms residue_of_single_three
end UnitaryResearch
