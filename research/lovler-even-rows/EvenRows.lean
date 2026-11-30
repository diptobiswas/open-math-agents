import OMAStatements.S_oeis_a327263
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
Even entries of David Lovler's sieved multiplication tables (OEIS A327263).
The original table and row predicate are imported from the registered statement.
-/

namespace EvenRows
open OMA.S_oeis_a327263

private theorem ee (i a b : ℕ) : U i (2*a) (2*b) = 2*(i*(a*b)) := by
  simp [U, offset, Nat.mul_comm 2 a, Nat.mul_comm 2 b]
  ring

private theorem eo (i a b : ℕ) : U i (2*a) (2*b+1) = 2*(a*(i*b+1)) := by
  simp [U, offset, Nat.mul_comm 2 a, Nat.mul_comm 2 b, Nat.add_div, Nat.add_mod]
  ring

private theorem oe (i a b : ℕ) : U i (2*a+1) (2*b) = 2*(b*(i*a+1)) := by
  simp [U, offset, Nat.mul_comm 2 a, Nat.mul_comm 2 b, Nat.add_div, Nat.add_mod]
  ring

private theorem oo (i a b : ℕ) : U i (2*a+1) (2*b+1) = 2*(i*a*b+a+b)+1 := by
  simp [U, offset, Nat.mul_comm 2 a, Nat.mul_comm 2 b, Nat.add_div, Nat.add_mod]
  ring_nf

/-- An even value survives precisely when its half is divisible by neither
the row number nor any larger integer congruent to one modulo the row number. -/
theorem even_criterion {i u : ℕ} (hu : 0 < u) :
    Row i (2*u) ↔ (¬ i ∣ u) ∧ ∀ j : ℕ, 0 < j → ¬ (i*j+1) ∣ u := by
  constructor
  · rintro ⟨_,exclude⟩
    constructor
    · rintro ⟨c,hc⟩
      have hcpos : 0<c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc; omega
      apply exclude
      exact ⟨2*1,2*c,by omega,by omega,by rw [ee,hc,one_mul]⟩
    · intro j hj
      rintro ⟨c,hc⟩
      have hcpos : 0<c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc; omega
      apply exclude
      exact ⟨2*c,2*j+1,by omega,by omega,by rw [eo,hc,Nat.mul_comm c]⟩
  · rintro ⟨hdiv,hmod⟩
    refine ⟨by omega,?_⟩
    rintro ⟨a,b,ha,hb,eq⟩
    obtain ⟨x, hx | hx⟩ := Nat.even_or_odd' a <;> obtain ⟨y, hy | hy⟩ := Nat.even_or_odd' b
    · rw [hx,hy,ee] at eq
      exact hdiv ⟨x*y,by omega⟩
    · rw [hx,hy,eo] at eq
      exact hmod y (by omega) ⟨x,by rw [Nat.mul_comm]; omega⟩
    · rw [hx,hy,oe] at eq
      exact hmod x (by omega) ⟨y,by rw [Nat.mul_comm]; omega⟩
    · rw [hx,hy,oo] at eq
      omega

/-- The initial run of even entries consists of 2,4,...,2(i-1). -/
theorem initial_run {i : ℕ} (hi : 2 ≤ i) :
    (∀ u, 0 < u → u < i → Row i (2*u)) ∧ ¬ Row i (2*i) := by
  constructor
  · intro u hu hlt
    apply (even_criterion hu).2
    refine ⟨fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hu h),?_⟩
    intro j hj hd
    have := Nat.le_of_dvd hu hd
    have := Nat.le_mul_of_pos_right i hj
    omega
  · intro h
    exact ((even_criterion (by omega)).1 h).1 dvd_rfl

/-- After the initial run, any block of i-1 consecutive even candidates
contains a missing entry. -/
theorem later_run_bound {i u : ℕ} (hi : 3 ≤ i) (hu : i ≤ u) :
    ∃ d < i-1, ¬ Row i (2*(u+d)) := by
  have hrem := Nat.mod_lt u (by omega : 0 < i)
  have hdiv := Nat.mod_add_div u i
  have hq : 0 < u/i := Nat.div_pos hu (by omega)
  by_cases h : u % i = 1
  · refine ⟨0,by omega,?_⟩
    simp only [Nat.add_zero]
    intro hx
    apply ((even_criterion (by omega)).1 hx).2 (u/i) hq
    rw [show i*(u/i)+1=u by omega]
  · by_cases h₀ : u % i = 0
    · refine ⟨0,by omega,?_⟩
      simp only [Nat.add_zero]
      exact fun hx => ((even_criterion (by omega)).1 hx).1 (Nat.dvd_of_mod_eq_zero h₀)
    · refine ⟨i-u%i,by omega,?_⟩
      intro hx
      apply ((even_criterion (by omega)).1 hx).1
      exact ⟨u/i+1,by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- Except at the prime equal to the row number, an even semiprime 2p
survives exactly when p is not one modulo i. -/
theorem twice_prime {i p : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (hip : i < p) :
    Row i (2*p) ↔ p % i ≠ 1 := by
  rw [even_criterion hp.pos]
  constructor
  · intro h hone
    have hq : 0 < p/i := Nat.div_pos (by omega) (by omega)
    apply h.2 (p/i) hq
    have heq := Nat.mod_add_div p i
    rw [hone] at heq
    rw [show i*(p/i)+1=p by omega]
  · intro h
    constructor
    · intro hd
      rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
    · intro j hj hd
      have hpos : 1 < i*j+1 := by have := Nat.mul_pos (by omega : 0 < i) hj; omega
      have heq := (Nat.dvd_prime_two_le hp hpos).mp hd
      apply h
      rw [← heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Every row from the third onward has infinitely many even entries.
In fact it contains 2p for every prime p greater than i with p = -1 modulo i. -/
theorem infinite_even_entries {i : ℕ} (hi : 3 ≤ i) :
    Set.Infinite {x : ℕ | Row i x ∧ Even x} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (j+1))
    (by omega : j+1 ≠ 0) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right j))
  change p % (j+1) = j % (j+1) at cong
  rw [Nat.mod_eq_of_lt (by omega : j < j+1)] at cong
  exact ⟨2*p,⟨(twice_prime (by omega) prime (by omega)).2 (by omega),⟨p,by omega⟩⟩,by omega⟩

/-- On odd halves larger than one, the fourth row detects precisely primes
congruent to three modulo four. -/
theorem four_odd {u : ℕ} (hu : 1 < u) (ho : u%2=1) :
    Row 4 (2*u) ↔ u.Prime ∧ u%4=3 := by
  have h₁ {d : ℕ} (hd : 1 < d) (hdv : d ∣ u) (h : Row 4 (2*u)) : d%4 = 3 := by
    have odd_d : d%2=1 := by
      by_contra! bad
      have hd₂ : 2 ∣ d := by omega
      have := hd₂.trans hdv
      omega
    by_contra! neg
    have hmod : d%4=1 := by omega
    have hd' := Nat.mod_add_div d 4
    have hq : 0 < d/4 := by omega
    apply ((even_criterion hu.le).1 h).2 (d/4) hq
    rwa [show 4*(d/4)+1=d by omega]
  constructor
  · intro h
    have hm := h₁ hu dvd_rfl h
    refine ⟨?_,hm⟩
    by_contra! hn
    obtain ⟨a,⟨b,hab⟩,ha,halt⟩ := Nat.exists_dvd_of_not_prime2 hu hn
    have hb : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    have ham := h₁ ha (hab ▸ dvd_mul_right a b) h
    have hbm := h₁ hb (hab ▸ dvd_mul_left b a) h
    rw [hab,Nat.mul_mod,ham,hbm] at hm
    contradiction
  · rintro ⟨hp,hm⟩
    apply (even_criterion hu.le).2
    refine ⟨by omega,?_⟩
    intro j hj hd
    rcases (Nat.dvd_prime hp).1 hd with he | he <;> omega

/-- Removing one factor of two from an even half preserves row-four membership
when the remaining factor is odd. -/
theorem four_double {u : ℕ} (hu : 0 < u) (ho : u%2=1) :
    Row 4 (2*(2*u)) ↔ Row 4 (2*u) := by
  rw [even_criterion (by omega),even_criterion hu]
  have hf : ¬4 ∣ 2*u := by omega
  have hg : ¬4 ∣ u := by omega
  simp only [hf,hg,not_false_eq_true,true_and]
  constructor
  · intro h j hj hd
    exact h j hj (dvd_mul_of_dvd_right hd 2)
  · intro h j hj hd
    apply h j hj
    have hc : Nat.Coprime (4*j+1) 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega) |>.symm
    exact hc.dvd_of_dvd_mul_left hd

/-- From u ≥ 4 onward, two successive even candidates in the fourth row
are exactly the pairs 4p, 4p+2 corresponding to Sophie Germain primes
p congruent to 3 modulo 4. -/
theorem fourth_row_pairs {u : ℕ} (hu : 4 ≤ u) :
    Row 4 (2*u) ∧ Row 4 (2*(u+1)) ↔
      ∃ p : ℕ, u=2*p ∧ p.Prime ∧ p%4=3 ∧ (2*p+1).Prime := by
  constructor
  · rintro ⟨h,k⟩
    have f (v : ℕ) (hv : 4 ≤ v) (ha : Row 4 (2*v)) : v%4=2 ∨ v%4=3 := by
      obtain ⟨h₀,h₁⟩ := (even_criterion (by omega)).1 ha
      have nq := h₁ (v/4) (by omega)
      have hr := Nat.mod_add_div v 4
      by_contra! hneg
      have he : v%4=1 := by omega
      apply nq
      rw [show 4*(v/4)+1=v by omega]
    have ha := f u hu h
    have hb := f (u+1) (by omega) k
    let p := u/2
    have up : u=2*p := by dsimp [p]; omega
    have oddp : p%2=1 := by dsimp [p]; omega
    have ppos : 1<p := by omega
    have hp := (four_odd ppos oddp).1 ((four_double (by omega) oddp).1 (up ▸ h))
    exact ⟨p,up,hp.1,hp.2,((four_odd (by omega) (by omega : (2*p+1)%2=1)).1 (up ▸ k)).1⟩
  · rintro ⟨p,rfl,hp,hm,hq⟩
    have oddp : p%2=1 := by omega
    exact ⟨(four_double hp.pos oddp).2 ((four_odd hp.one_lt oddp).2 ⟨hp,hm⟩),
      (four_odd hq.one_lt (by omega)).2 ⟨hq,by omega⟩⟩

end EvenRows

#print axioms EvenRows.even_criterion
#print axioms EvenRows.initial_run
#print axioms EvenRows.later_run_bound
#print axioms EvenRows.infinite_even_entries

#print axioms EvenRows.fourth_row_pairs
