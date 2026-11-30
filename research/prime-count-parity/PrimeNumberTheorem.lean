import Mathlib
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

open Filter
open scoped Topology

/-- The ordinary prime number theorem implies the precise marked-window bound. -/
theorem from_pnt
    (pnt : Tendsto (fun X : ℕ => (Nat.count Nat.Prime X : ℝ)*Real.log X / X)
      atTop (𝓝 1)) (ε : ℝ) (eps : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (1/32-ε)*(X:ℝ) ≤ ((∑ m ∈ Finset.range X, (Nat.primeCounting m/2 -
        Nat.count Nat.Prime (m+1-⌊Real.log (X:ℝ)/16⌋₊)/2) : ℕ) : ℝ) := by
  let w := fun X : ℕ => ⌊Real.log (X:ℝ)/16⌋₊
  have logs : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have scales : Tendsto (fun X : ℕ => Real.log (X:ℝ)/16) atTop atTop :=
    logs.atTop_div_const (by norm_num)
  have ratios : Tendsto (fun X : ℕ => (w X : ℝ)/(Real.log X/16)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp scales
  have ideal : Tendsto (fun X : ℕ => (w X:ℝ)*(Nat.count Nat.Prime X:ℝ)/(2*(X:ℝ))) atTop
      (𝓝 (1/32:ℝ)) := by
    have z := (ratios.mul pnt).div_const 32
    rw [one_mul] at z
    apply z.congr'
    filter_upwards [logs.eventually_gt_atTop 1,eventually_ge_atTop 2] with X lg xp
    have lne : Real.log (X:ℝ) ≠ 0 := by linarith
    have xne : (X:ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    field_simp
    <;> ring
  have negligible : Tendsto (fun X : ℕ => (Real.log (X:ℝ))^2/(X:ℝ)) atTop (𝓝 0) := by
    have t := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_two,Real.rpow_one,Function.comp_def] using t.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim1 := ideal.eventually (lt_mem_nhds (show 1/32-ε/2 < (1/32:ℝ) by linarith))
  have lim2 := negligible.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
  filter_upwards [lim1,lim2,logs.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hi tiny lg xp
  change 1/32-ε/2 < (w X:ℝ)*(Nat.count Nat.Prime X:ℝ)/(2*(X:ℝ)) at hi
  change (Real.log (X:ℝ))^2/(X:ℝ) < ε/4 at tiny
  have xpos : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have fl : (w X : ℝ) ≤ Real.log (X:ℝ)/16 := Nat.floor_le (by linarith)
  have logle := Real.log_le_sub_one_of_pos xpos
  have xn : (w X:ℝ) ≤ X := by linarith
  have fits : w X ≤ X := by exact_mod_cast xn
  have divbound : Nat.count Nat.Prime X ≤ 2*(Nat.count Nat.Prime X/2)+1 := by omega
  let M := ∑ m ∈ Finset.range X, (Nat.primeCounting m / 2 - Nat.count Nat.Prime (m+1-w X)/2)
  have disc : w X*(Nat.count Nat.Prime X/2) ≤ M + (w X)^2 := discrepancy fits
  have prod := Nat.mul_le_mul_left (w X) divbound
  have total : w X*Nat.count Nat.Prime X ≤ 2*M+2*(w X)^2+w X := by nlinarith only [disc,prod]
  have realTotal : (w X:ℝ)*(Nat.count Nat.Prime X:ℝ) ≤ 2*(M:ℝ)+2*(w X:ℝ)^2+w X := by exact_mod_cast total
  have ww : (w X:ℝ) ≤ Real.log (X:ℝ) := by linarith
  have square := mul_self_le_mul_self (show 0≤(w X:ℝ) by positivity) ww
  have lp := mul_nonneg (sub_nonneg.mpr lg) (show 0 ≤ Real.log (X:ℝ) by linarith)
  rw [lt_div_iff₀ (by positivity)] at hi
  rw [div_lt_iff₀ xpos] at tiny
  change _ ≤ (M:ℝ)
  nlinarith only [hi,tiny,realTotal,square,lp,ww]

end PrimeWindowMass
#print axioms PrimeWindowMass.from_pnt
