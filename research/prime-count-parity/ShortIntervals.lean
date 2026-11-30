import Mathlib

namespace ThreePrimeWindows
open Filter
open scoped Classical
noncomputable section

def short (lam : ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.range Y).filter fun n => 0<n ∧
    Nat.count Nat.Prime (n+⌊lam*Real.log n⌋₊+1) - Nat.count Nat.Prime n = 3

def windows (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun m =>
    3 ≤ Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X:ℝ)/16⌋₊)

/-- A positive proportion of short intervals containing exactly three primes
transfers to fixed integer windows, including the rounding and the endpoints. -/
theorem transfer (lam c : ℝ) (lh : 0 < lam) (small : lam ≤ 1/32) (pos : 0<c)
    (published : ∀ᶠ Y : ℕ in atTop, c*Y ≤ ((short lam Y).card : ℝ)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X : ℕ in atTop, δ*X ≤ ((windows X).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 published
  have logs : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+4),logs.eventually_ge_atTop 32] with X large logbig
  let h : ℕ := ⌊Real.log (X:ℝ)/16⌋₊
  have xpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 1≤h := by
    apply Nat.le_floor
    push_cast
    linarith
  have upper : h ≤ X/2 := by
    have hf : (h:ℝ) ≤ Real.log (X:ℝ)/16 := Nat.floor_le (by linarith)
    have logle := Real.log_le_sub_one_of_pos xpos
    have h2 : (2:ℝ)*h ≤ X := by linarith
    have hh : 2*h ≤ X := by exact_mod_cast h2
    omega
  have map (n : ℕ) (hn : n ∈ short lam (X/2)) : n+(h-1) ∈ windows X := by
    obtain ⟨rng,positive,three⟩ := Finset.mem_filter.mp hn
    have nlt := Finset.mem_range.mp rng
    have nle : (n:ℝ)≤X := by exact_mod_cast (show n≤X by omega)
    have nr : (0:ℝ)<n := by exact_mod_cast positive
    have ln := Real.log_le_log nr nle
    have ln0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast positive)
    have lnX0 : 0 ≤ Real.log (X:ℝ) := by linarith
    have hf := Nat.floor_le (show 0 ≤ lam*Real.log n by positivity)
    have le1 := mul_le_mul_of_nonneg_left ln lh.le
    have le2 := mul_le_mul_of_nonneg_right small lnX0
    have fits : ⌊lam*Real.log n⌋₊+1 ≤ h := by
      apply Nat.le_floor
      push_cast
      linarith
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    have eq : n+(h-1)+1-h=n := by omega
    change 3 ≤ Nat.count Nat.Prime (n+(h-1)+1) - Nat.count Nat.Prime (n+(h-1)+1-h)
    rw [eq]
    have cm := Nat.count_monotone Nat.Prime (show n+⌊lam*Real.log n⌋₊+1≤n+(h-1)+1 by omega)
    omega
  have card : (short lam (X/2)).card ≤ (windows X).card := by
    apply Finset.card_le_card_of_injOn (fun n => n+(h-1)) map
    intro x _ y _ he
    exact Nat.add_right_cancel he
  have shortlow := hN (X/2) (by omega)
  have ratio : X ≤ 4*(X/2) := by omega
  have ratioR : (X:ℝ) ≤ 4*((X/2:ℕ):ℝ) := by exact_mod_cast ratio
  have mul := mul_le_mul_of_nonneg_left ratioR pos.le
  have cardR : ((short lam (X/2)).card:ℝ) ≤ (windows X).card := by exact_mod_cast card
  linarith
end
end ThreePrimeWindows
#print axioms ThreePrimeWindows.transfer
