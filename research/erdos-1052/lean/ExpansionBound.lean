import FiniteExchange

/-! A constructive limit for each component in a representation of a fixed
unitary abundancy by a prescribed number of positive prime powers. -/
namespace UnitaryResearch.ExpansionBound

def ratio : List ℕ → ℚ
  | [] => 1
  | x::xs => (1+1/(x:ℚ))*ratio xs

def cap (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let first := (2^(k+1)-1)*D
    max first (cap (D*(first+1)) k)

private theorem cap_mono (k : ℕ) {d D : ℕ} (le : d≤D) : cap d k ≤ cap D k := by
  induction k generalizing d D with
  | zero => rfl
  | succ k ih =>
    simp only [cap]
    have first := Nat.mul_le_mul_left (2^(k+1)-1) le
    exact max_le_max first (ih (Nat.mul_le_mul le (Nat.add_le_add_right first 1)))

private theorem at_least_one (xs : List ℕ) : 1≤ratio xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1≤(1+1/(x:ℚ))*ratio xs
    have a : (0:ℚ)≤1/x := by positivity
    nlinarith

private theorem least_bound (xs : List ℕ) (x : ℕ) (xp : 0<x) (lower : ∀ y∈xs,x≤y) :
    ratio xs ≤ 1+((2:ℚ)^xs.length-1)/x := by
  induction xs with
  | nil => simp [ratio]
  | cons y ys ih =>
    have le := lower y (by simp)
    have yp : 0<y := lt_of_lt_of_le xp le
    have h := ih (fun z hz => lower z (List.mem_cons_of_mem _ hz))
    have xq : (0:ℚ)<x := by exact_mod_cast xp
    have yq : (0:ℚ)<y := by exact_mod_cast yp
    have uno : (1:ℚ)/y ≤ 1/x := one_div_le_one_div_of_le xq (by exact_mod_cast le)
    have inv : (1:ℚ)/x ≤ 1 := (div_le_one xq).mpr (by exact_mod_cast xp)
    have t : 1 ≤ (2:ℚ)^ys.length := one_le_pow₀ (by norm_num)
    change (1+1/(y:ℚ))*ratio ys ≤ 1+(2^(ys.length+1)-1)/x
    calc
      _ ≤ (1+1/(x:ℚ))*(1+((2:ℚ)^ys.length-1)/x) :=
        mul_le_mul (by linarith) h (by linarith [at_least_one ys]) (by positivity)
      _ ≤ _ := by
        have nonneg : 0≤((2:ℚ)^ys.length-1)/x := div_nonneg (by linarith) xq.le
        have m := mul_le_mul_of_nonneg_right inv nonneg
        rw [pow_succ]
        ring_nf at m ⊢
        linarith

theorem component_bound {xs : List ℕ} {N D : ℕ} (dp : 0<D)
    (positive : ∀ x∈xs,0<x) (sorted : xs.Pairwise (·≤·))
    (product : ratio xs=(N:ℚ)/D) : ∀ x∈xs, x≤cap D xs.length := by
  induction xs generalizing N D with
  | nil => simp
  | cons x xs ih =>
    have xp := positive x (by simp)
    have xq : (0:ℚ)<x := by exact_mod_cast xp
    have dq : (0:ℚ)<D := by exact_mod_cast dp
    have lower := (List.pairwise_cons.mp sorted).1
    have ub := least_bound (x::xs) x xp (by simpa using lower)
    have tail := at_least_one xs
    have gt : 1<ratio (x::xs) := by
      change 1<(1+1/(x:ℚ))*ratio xs
      have := one_div_pos.mpr xq
      nlinarith
    rw [product,lt_div_iff₀ dq,one_mul] at gt
    have nd : D<N := by exact_mod_cast gt
    rw [product,List.length_cons] at ub
    have small : (x:ℚ) ≤ ((2:ℚ)^(xs.length+1)-1)*D := by
      have intgap : (D:ℚ)+1≤N := by exact_mod_cast nd
      have := (div_le_iff₀ dq).mp ub
      have h := mul_le_mul_of_nonneg_right (intgap.trans this) xq.le
      field_simp at h
      nlinarith
    let u := (2^(xs.length+1)-1)*D
    have xu : x≤u := by
      dsimp [u]
      have co : ((((2^(xs.length+1)-1)*D:ℕ):ℚ)) = ((2:ℚ)^(xs.length+1)-1)*D := by
        rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),Nat.cast_pow]; norm_num
      exact_mod_cast (show (x:ℚ)≤((((2^(xs.length+1)-1)*D:ℕ):ℚ)) by rw [co]; exact small)
    have next : ratio xs=(N*x:ℕ)/(D*(x+1):ℕ) := by
      change (1+1/(x:ℚ))*ratio xs=(N:ℚ)/D at product
      push_cast
      field_simp at product ⊢
      nlinarith
    have tailbound := ih (Nat.mul_pos dp (Nat.succ_pos x))
      (fun y hy => positive y (List.mem_cons_of_mem _ hy)) (List.pairwise_cons.mp sorted).2 next
    intro y hy
    rcases List.mem_cons.mp hy with eq|mem
    · subst y; exact xu.trans (le_max_left _ _)
    · apply (tailbound y mem).trans
      exact (cap_mono xs.length (Nat.mul_le_mul_left D (Nat.add_le_add_right xu 1))).trans (le_max_right _ _)

#print axioms component_bound
end UnitaryResearch.ExpansionBound
