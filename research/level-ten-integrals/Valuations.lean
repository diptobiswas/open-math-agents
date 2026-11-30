import Mathlib

namespace LevelTenResidues

/-- The valuation of the even moment of degree `2*j`. -/
def momentVal (j : ℕ) : ℕ := padicValNat 2 (Nat.centralBinom j)

/-- Each step can increase the valuation of a central binomial coefficient by at most one. -/
theorem momentVal_succ (j : ℕ) :
    padicValNat 2 (j+1) + momentVal (j+1) = 1 + momentVal j := by
  have h := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ j)
  rw [padicValNat.mul (by omega) (Nat.centralBinom_pos _).ne',
      padicValNat.mul (by positivity) (Nat.centralBinom_pos _).ne',
      padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*j+1 by omega)] at h
  simpa [momentVal, padicValNat.self (by decide : 1 < 2)] using h

theorem momentVal_add_le (j r : ℕ) : momentVal (j+r) ≤ momentVal j + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := momentVal_succ (j+r)
    change momentVal ((j+r)+1) ≤ (momentVal j+r)+1
    omega

/-- In even total degree, the first term has strictly lower valuation than every later term. -/
theorem even_dominance (j r c : ℕ) (hr : 0 < r) :
    momentVal (j+r) < padicValNat 2 (c.choose (2*r)) + 4*r + momentVal j := by
  have h := momentVal_add_le j r
  omega

/-- An odd lower index preserves all factors of two from the upper index. -/
theorem odd_choose_val (n r : ℕ) (hr : 2*r ≤ n) :
    padicValNat 2 (n+1) ≤ padicValNat 2 ((n+1).choose (2*r+1)) := by
  have h := congrArg (padicValNat 2) (Nat.add_one_mul_choose_eq n (2*r))
  rw [padicValNat.mul (by omega) (Nat.choose_pos hr).ne',
      padicValNat.mul (Nat.choose_pos (by omega)).ne' (by omega),
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*r+1 by omega)] at h
  omega

/-- In odd total degree, the first nonzero term again has strictly lowest valuation. -/
theorem odd_dominance (j r n : ℕ) (hr : 0 < r) (hc : 2*r ≤ n) :
    2 + padicValNat 2 (n+1) + momentVal (j+r) <
      2 + 4*r + padicValNat 2 ((n+1).choose (2*r+1)) + momentVal j := by
  have h := momentVal_add_le j r
  have ht := odd_choose_val n r hc
  omega

/-- Integer terms with larger valuations cannot cancel the distinguished term. -/
theorem sum_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℤ) (a : ℤ) (ha : a ≠ 0)
    (h : ∀ i ∈ s, f i = 0 ∨ padicValInt 2 a < padicValInt 2 (f i)) :
    a + ∑ i ∈ s, f i ≠ 0 := by
  intro eq
  let e := padicValInt 2 a + 1
  have hd : (2 : ℤ)^e ∣ ∑ i ∈ s, f i := by
    apply Finset.dvd_sum
    intro i hi
    apply (padicValInt_dvd_iff (p := 2) e (f i)).2
    rcases h i hi with hz | hv
    · exact Or.inl hz
    · exact Or.inr hv
  have hneg : a = -(∑ i ∈ s, f i) := by omega
  have hda : (2 : ℤ)^e ∣ a := by
    calc
      (2 : ℤ)^e ∣ -(∑ i ∈ s, f i) := dvd_neg.mpr hd
      _ = a := hneg.symm
  have hh := (padicValInt_dvd_iff (p := 2) e a).1 hda
  dsimp [e] at hh
  omega

end LevelTenResidues
