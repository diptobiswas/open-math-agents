import Mathlib
open Finset
open scoped Pointwise

namespace MixedPowers

private theorem power_image_size {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    p-1 ≤ d * (((Finset.univ : Finset (ZMod p)).image (fun x => x^d)).card-1) := by
  classical
  let S := (Finset.univ : Finset (ZMod p)).erase 0
  let f := fun x : ZMod p => x^d
  let T := Finset.univ.image f
  have hz : (0 : ZMod p) ∈ T := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp [f,hd.ne']⟩
  have maps : ∀ x ∈ S, f x ∈ T.erase 0 := by
    intro x hx
    apply Finset.mem_erase.mpr
    exact ⟨pow_ne_zero _ (Finset.mem_erase.mp hx).1,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have fibers (a : ZMod p) : (S.filter fun x => f x = a).card ≤ d := by
    have sub : (S.filter fun x => f x=a) ⊆ (Polynomial.nthRoots d a).toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d a))
  have size : S.card ≤ (T.erase 0).card*d := by
    by_contra! h
    obtain ⟨a,_,ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps h
    exact (Nat.not_lt_of_ge (fibers a)) ha
  simpa [S, Finset.card_erase_of_mem hz, Nat.mul_comm] using size

/-- Every residue modulo every prime is a square plus a cube minus a fifth power. -/
theorem prime_surjective (p : ℕ) (hp : p.Prime) (m : ZMod p) :
    ∃ x y z : ZMod p, m+x^5 = y^2+z^3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := fun d : ℕ => (Finset.univ : Finset (ZMod p)).image (fun x => x^d)
  have ne (d : ℕ) : (S d).Nonempty := Finset.univ_nonempty.image _
  have b₂ := power_image_size (p:=p) (by decide : 0<2)
  have b₃ := power_image_size (p:=p) (by decide : 0<3)
  have b₅ := power_image_size (p:=p) (by decide : 0<5)
  change p-1 ≤ 2*((S 2).card-1) at b₂
  change p-1 ≤ 3*((S 3).card-1) at b₃
  change p-1 ≤ 5*((S 5).card-1) at b₅
  have hab := ZMod.cauchy_davenport hp (ne 2) (ne 3)
  have all := ZMod.cauchy_davenport hp ((ne 2).add (ne 3)) (ne 5)
  have nonempty := Finset.Nonempty.card_pos (ne 5)
  have prime_ge_two := hp.two_le
  have pos2 := Finset.Nonempty.card_pos (ne 2)
  have pos3 := Finset.Nonempty.card_pos (ne 3)
  have pos23 := Finset.Nonempty.card_pos ((ne 2).add (ne 3))
  have enough : p ≤ (S 2+S 3+S 5).card := by omega
  have full : S 2+S 3+S 5 = Finset.univ := Finset.eq_univ_of_card _ (by
    apply Nat.le_antisymm
    · simpa using (Finset.card_le_univ (S 2+S 3+S 5))
    · simpa using enough)
  have hm : m ∈ S 2+S 3+S 5 := by rw [full]; exact Finset.mem_univ _
  obtain ⟨s,hs,t,ht,he⟩ := Finset.mem_add.mp hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨-x,y,z,by rw [←he]; ring⟩


/-- Each prime has a solution with at least one invertible partial derivative. -/
theorem smooth_prime (p : ℕ) (hp : p.Prime) (m : ZMod p) :
    ∃ x y z : ZMod p, m+x^5=y^2+z^3 ∧
      ((5:ZMod p)*x^4 ≠ 0 ∨ (2:ZMod p)*y ≠ 0 ∨ (3:ZMod p)*z^2 ≠ 0) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases p2 : p = 2
  · subst p
    revert m
    decide
  by_cases p3 : p = 3
  · subst p
    revert m
    decide
  by_cases p5 : p = 5
  · subst p
    revert m
    decide
  have two : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => p2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have three : (3:ZMod p) ≠ 0 := by
    change ((3:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => p3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left hp.ne_one)
  have five : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => p5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one)
  by_cases hm : m=0
  · exact ⟨1,1,0,by simp [hm],Or.inl (by simpa using five)⟩
  obtain ⟨x,y,z,h⟩ := prime_surjective p hp m
  refine ⟨x,y,z,h,?_⟩
  by_contra! bad
  have hx : x=0 := by simpa [five] using bad.1
  have hy : y=0 := by simpa [two] using bad.2.1
  have hz : z=0 := by simpa [three] using bad.2.2
  exact hm (by simpa [hx,hy,hz] using h)


open Polynomial

private theorem lift_simple {p : ℕ} (hp : p.Prime) (f : ℤ[X]) (a : ℤ)
    (ha : (p : ℤ) ∣ f.eval a) (hd : ((f.derivative.eval a : ℤ) : ZMod p) ≠ 0) (k : ℕ) :
    ∃ t : ℤ, (p : ℤ)^(k+1) ∣ f.eval t ∧ ((f.derivative.eval t : ℤ) : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => exact ⟨a,by simpa using ha,hd⟩
  | succ k ih =>
    obtain ⟨t,⟨q,hq⟩,ht⟩ := ih
    let P := (p : ℤ)^(k+1)
    obtain ⟨s,hs⟩ := ZMod.intCast_surjective (-(q : ZMod p) / ((f.derivative.eval t : ℤ) : ZMod p))
    have hlin : (p : ℤ) ∣ f.derivative.eval t * s + q := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hs]
      field_simp
      ring
    obtain ⟨b,hb⟩ := hlin
    obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add t (P*s)
    refine ⟨t+P*s,⟨c*(p:ℤ)^k*s^2+b,?_⟩,?_⟩
    · rw [← hc,hq]
      change c*(P*s)^2 + f.derivative.eval t*(P*s) + P*q = _
      calc
        _ = c*(P*s)^2 + P*(f.derivative.eval t*s+q) := by ring
        _ = _ := by rw [hb]; dsimp [P]; ring
    · obtain ⟨v,hv⟩ := f.derivative.exists_mul_sq_add_linear_part_eq_eval_add t (P*s)
      rw [← hv]
      simpa [P, Int.cast_add,Int.cast_mul,Int.cast_pow] using ht

private theorem lift_coordinate {p : ℕ} (hp : p.Prime) (f : ℤ[X]) (a : ℤ)
    (ha : ((f.eval a : ℤ) : ZMod p) = 0) (hd : ((f.derivative.eval a : ℤ) : ZMod p) ≠ 0) (k : ℕ) :
    ∃ t : ℤ, ((f.eval t : ℤ) : ZMod (p^(k+1))) = 0 := by
  obtain ⟨t,ht,_⟩ := lift_simple hp f a ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha) hd k
  exact ⟨t,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast ht)⟩


theorem prime_power_surjective (p : ℕ) (hp : p.Prime) (k : ℕ) (m : ZMod (p^(k+1))) :
    ∃ x y z : ZMod (p^(k+1)), m+x^5=y^2+z^3 := by
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective m
  obtain ⟨x,y,z,h,hd⟩ := smooth_prime p hp (m : ZMod p)
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
  rcases hd with hx|hy|hz
  · let f : ℤ[X] := X^5+C (m-y^2-z^3)
    obtain ⟨t,ht⟩ := lift_coordinate hp f x (by simp [f]; linear_combination h)
      (by simp only [f,derivative_add,derivative_C,add_zero,derivative_X_pow]; simpa using hx) k
    refine ⟨t,y,z,?_⟩
    simp [f] at ht
    linear_combination ht
  · let f : ℤ[X] := X^2+C (z^3-m-x^5)
    obtain ⟨t,ht⟩ := lift_coordinate hp f y (by simp [f]; linear_combination -h)
      (by simp only [f,derivative_add,derivative_C,add_zero,derivative_X_pow]; simpa using hy) k
    refine ⟨x,t,z,?_⟩
    simp [f] at ht
    linear_combination -ht
  · let f : ℤ[X] := X^3+C (y^2-m-x^5)
    obtain ⟨t,ht⟩ := lift_coordinate hp f z (by simp [f]; linear_combination -h)
      (by simp only [f,derivative_add,derivative_C,add_zero,derivative_X_pow]; simpa using hz) k
    refine ⟨x,y,t,?_⟩
    simp [f] at ht
    linear_combination -ht

/-- There is no finite congruence obstruction to the equation in A266528. -/
theorem all_moduli (n : ℕ) : 0 < n → ∀ m : ZMod n, ∃ x y z : ZMod n, m+x^5=y^2+z^3 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    intro _ m
    exact ⟨0,0,0,Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact fun _ => prime_power_surjective p hp k
  | coprime a b ha hb hab ia ib =>
    intro _ m
    let e := ZMod.chineseRemainder hab
    obtain ⟨x,y,z,h⟩ := ia (by omega) (e m).1
    obtain ⟨u,v,w,h'⟩ := ib (by omega) (e m).2
    refine ⟨e.symm (x,u),e.symm (y,v),e.symm (z,w),e.injective ?_⟩
    simp only [map_add,map_pow,RingEquiv.apply_symm_apply]
    exact Prod.ext h h'


/-- Positive integer representatives exist for every target modulo every positive modulus. -/
theorem positive_congruence (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^5 ≡ y^2+z^3 [ZMOD (n : ℤ)] := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,y,z,h⟩ := all_moduli n hn (m : ZMod n)
  let rep := fun t : ZMod n => (t.val : ℤ) + (n : ℤ)
  have pos (t : ZMod n) : 0<rep t := by dsimp [rep]; positivity
  have red (t : ZMod n) : ((rep t : ℤ) : ZMod n)=t := by simp [rep]
  refine ⟨rep x,rep y,rep z,pos _,pos _,pos _,?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simpa only [red] using h

end MixedPowers
#print axioms MixedPowers.prime_surjective

#print axioms MixedPowers.smooth_prime

#print axioms MixedPowers.all_moduli

#print axioms MixedPowers.positive_congruence
