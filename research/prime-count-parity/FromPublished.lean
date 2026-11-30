import OMAStatements.S_oeis_a057811

namespace ParityWindows
open Filter OMA.S_oeis_a057811
open scoped Classical
noncomputable section

/-- The prime indices at the two ends of an interval determine its parity contribution. -/
theorem local_count (lo hi flag : ℕ) (ordered : lo ≤ hi)
    (lastEven : lo < hi → Even hi → 1 ≤ flag) :
    hi/2-lo/2 + (if 3≤hi-lo then 1 else 0) ≤ flag + (hi-lo).choose 2 := by
  by_cases many : 3 ≤ hi-lo
  · have h := Nat.mul_le_mul_left (hi-lo) (show 2 ≤ hi-lo-1 by omega)
    rw [if_pos many,Nat.choose_two_right]
    omega
  · rw [if_neg many,add_zero]
    obtain z | o | t : hi-lo=0 ∨ hi-lo=1 ∨ hi-lo=2 := by omega
    · omega
    · rw [o]
      by_cases parity : Even hi
      · have h := lastEven (by omega) parity
        omega
      · rw [Nat.even_iff] at parity
        omega
    · rw [t]
      have h : (2:ℕ).choose 2=1 := by decide
      omega

/-- Summing the interval inequality, with any fixed window width. -/
theorem count_bound (X w : ℕ) (lo hi : ℕ → ℕ)
    (low : ∀ m, lo m = Nat.count Nat.Prime (m+1-w))
    (high : ∀ m, hi m = Nat.primeCounting m) :
    (∑ m ∈ Finset.range X, (hi m/2 - lo m/2)) +
    (∑ m ∈ Finset.range X, if 3 ≤ hi m-lo m then 1 else 0) ≤
    Nat.count P X + ∑ m ∈ Finset.range X, (hi m-lo m).choose 2 := by
  have one (m : ℕ) : hi m/2-lo m/2 + (if 3 ≤ hi m-lo m then 1 else 0) ≤
      (if P m then 1 else 0) + (hi m-lo m).choose 2 := by
    apply local_count
    · rw [low,high]
      exact Nat.count_monotone Nat.Prime (Nat.sub_le _ _)
    · intro positive even
      have h : 0 < m := by
        by_contra! zero
        have zm : m=0 := by omega
        have h0 : hi m = 0 := by rw [high,zm]; exact Nat.primeCounting_zero
        omega
      rw [high] at even
      simp [show P m from ⟨h,even⟩]
  rw [Nat.count_eq_card_filter_range,Finset.card_filter]
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.range X) (fun m _ => one m)

end
end ParityWindows

namespace IndexDensityDeduction
open Filter ParityWindows OMA.S_oeis_a057811
open scoped Classical
noncomputable section

/-- Prime number theorem for the mean number of even-index primes in a window. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
  (1/32-ε)*(X : ℝ) ≤ ((∑ m ∈ Finset.range X, (Nat.primeCounting m / 2 - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊) / 2)) : ℕ)

/-- Integrated upper-bound sieve for pairs of primes at distance below the window length. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
  (((∑ m ∈ Finset.range X, (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)).choose 2) : ℕ) : ℝ) ≤ (1/64+ε)*X

/-- A positive proportion of the windows contain at least three primes. -/
def H3 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, δ*X ≤ ((∑ m ∈ Finset.range X, if 3 ≤ (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) then 1 else 0 : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a057811.main := by
  intro mean sieve dense
  obtain ⟨δ,hδ,windows⟩ := dense
  have density : ∀ᶠ X : ℕ in atTop, X ≤ 64*Nat.count P X := by
    filter_upwards [mean (δ/2) (by linarith),sieve (δ/2) (by linarith),windows] with X hm hs hw
    have hc : (((∑ m ∈ Finset.range X, (Nat.primeCounting m / 2 - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊) / 2)) : ℕ) : ℝ)+((∑ m ∈ Finset.range X, if 3 ≤ (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) then 1 else 0 : ℕ) : ℝ) ≤ (Nat.count P X : ℝ)+((∑ m ∈ Finset.range X, (Nat.primeCounting m - Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)).choose 2) : ℕ) := by
      exact_mod_cast count_bound X (⌊Real.log (X : ℝ) / 16⌋₊) (fun m => Nat.count Nat.Prime (m+1-⌊Real.log (X : ℝ) / 16⌋₊)) Nat.primeCounting (fun _ => rfl) (fun _ => rfl)
    have h : (X : ℝ) ≤ 64*(Nat.count P X : ℝ) := by nlinarith only [hm,hs,hw,hc]
    exact_mod_cast h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 density
  let f : ℕ → ℝ := fun n => if n≤N then (a n : ℝ)+1 else 0
  refine ⟨f,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop N] with n hn
    simp [f,not_le.mpr hn]
  · intro n pos
    by_cases low : n≤N
    · simp only [f,if_pos low]
      linarith [show (0:ℝ) ≤ n by positivity]
    · have c := hN (64*n) (by omega)
      have h : a n < 64*n := Nat.nth_lt_of_lt_count (p:=P) (by omega)
      simp only [f,if_neg low,add_zero]
      exact_mod_cast h

end
end IndexDensityDeduction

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

namespace WindowPairWeights
open Finset
open scoped Classical
noncomputable section

def window (F : Finset ℕ) (h m : ℕ) := F.filter fun p => p ≤ m ∧ m < p+h

def span (s : Finset ℕ) := if ne : s.Nonempty then s.max' ne - s.min' ne else 0

/-- The total number of pairs seen by the sliding windows is at most the sum
of their triangular weights. This works for every finite set of integers. -/
theorem pair_bound (F : Finset ℕ) (h X : ℕ) :
    ∑ m ∈ range X, ((window F h m).card.choose 2) ≤
    ∑ s ∈ F.powersetCard 2, (h - span s) := by
  have count (m : ℕ) : (window F h m).card.choose 2 =
      ∑ s ∈ F.powersetCard 2, if s ⊆ window F h m then 1 else 0 := by
    rw [← Finset.card_filter,← Finset.card_powersetCard]
    congr 1
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun ⟨w,sz⟩ => ⟨⟨w.trans (Finset.filter_subset _ _),sz⟩,w⟩,
      fun ⟨⟨_,sz⟩,w⟩ => ⟨w,sz⟩⟩
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s hs
  have sz := (Finset.mem_powersetCard.mp hs).2
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have sorted : s.min' ne ≤ s.max' ne := s.min'_le _ (s.max'_mem ne)
  rw [← Finset.card_filter,← Finset.card_range (h-span s)]
  apply Finset.card_le_card_of_injOn (fun m => m - s.max' ne)
  · intro m hm
    have sub := (Finset.mem_filter.mp hm).2
    have lo := (Finset.mem_filter.mp (sub (s.max'_mem ne))).2.1
    have hi := (Finset.mem_filter.mp (sub (s.min'_mem ne))).2.2
    apply Finset.mem_range.mpr
    simp only [span,dif_pos ne]
    omega
  · intro x hx y hy eq
    have lowx := (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 (s.max'_mem ne))).2.1
    have lowy := (Finset.mem_filter.mp ((Finset.mem_filter.mp hy).2 (s.max'_mem ne))).2.1
    change x - s.max' ne = y - s.max' ne at eq
    omega

end
end WindowPairWeights

namespace PrimePairIntegration
open Finset
open scoped Classical
noncomputable section

/-- Discrete integration of the cumulative close-pair counts. -/
theorem discrete_integral {ι : Type*} (s : Finset ι) (gap : ι → ℕ) (h : ℕ) :
    (∑ d ∈ s, (h-gap d)) =
      ∑ j ∈ range h, (s.filter fun d => gap d ≤ j).card := by
  have term (d : ι) : h-gap d = ∑ j ∈ range h, if gap d ≤ j then 1 else 0 := by
    rw [← Finset.card_filter]
    have seteq : (range h).filter (fun j => gap d ≤ j) = Ico (gap d) h := by
      ext j; simp [and_comm]
    rw [seteq,Nat.card_Ico]
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_filter]

/-- An affine upper bound integrates with factor one half. The remainder is
the area of a rectangle; the formula works at every integer cutoff. -/
theorem integrate_affine {ι : Type*} (s : Finset ι) (gap : ι → ℕ) (h : ℕ)
    (slope remainder : ℝ) (hs : 0 ≤ slope)
    (bound : ∀ j < h, ((s.filter fun d => gap d ≤ j).card : ℝ) ≤ slope*j+remainder) :
    ((∑ d ∈ s, (h-gap d) : ℕ) : ℝ) ≤ slope*(h:ℝ)^2/2+remainder*h := by
  rw [discrete_integral]
  push_cast
  have le := Finset.sum_le_sum (s:=range h) (fun j hj => bound j (mem_range.mp hj))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at le
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at le
  have identity (k : ℕ) : (∑ j ∈ range k,(j:ℝ))= (k:ℝ)*((k:ℝ)-1)/2 := by
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  rw [identity] at le
  have hx : (0:ℝ)≤h := by positivity
  nlinarith [mul_nonneg hs hx]


/-- Integrating the coefficient eight in the close-prime-pair bound up to
one sixteenth of log X gives the coefficient one sixty-fourth. -/
theorem sieve_constant {ι : Type*} (s : Finset ι) (gap : ι → ℕ) (h : ℕ)
    {X L ε : ℝ} (xpos : 0 ≤ X) (lpos : 0 < L) (epos : 0 ≤ ε) (cut : (h:ℝ) ≤ L/16)
    (sieve : ∀ j < h, ((s.filter fun d => gap d ≤ j).card : ℝ) ≤
       (8*X/L^2)*j + ε*X/L) :
    ((∑ d ∈ s, (h-gap d) : ℕ) : ℝ) ≤ (1/64 + ε/16)*X := by
  have slope : 0 ≤ 8*X/L^2 := by positivity
  have rem : 0 ≤ ε*X/L := by positivity
  have squared := mul_self_le_mul_self (show 0 ≤ (h:ℝ) by positivity) cut
  have first := mul_le_mul_of_nonneg_left squared slope
  have second := mul_le_mul_of_nonneg_left cut rem
  calc
    _ ≤ (8*X/L^2)*(h:ℝ)^2/2 + (ε*X/L)*h := integrate_affine s gap h _ _ slope sieve
    _ ≤ (8*X/L^2)*(L/16)^2/2 + (ε*X/L)*(L/16) := by nlinarith only [first,second]
    _ = _ := by field_simp; ring

end
end PrimePairIntegration

namespace PrimePairUpperBound
open Filter
open scoped Topology
noncomputable section

/-- A linear limit-superior estimate at each fixed positive cutoff is uniform
up to an arbitrary additive error on the entire unit interval. -/
theorem uniformize (F : ℕ → ℝ → ℝ) (mono : ∀ X, Monotone (F X))
    (bounds : ∀ t : ℝ, 0<t → ∀ η : ℝ, 0<η → ∀ᶠ X : ℕ in atTop, F X t ≤ 8*t+η)
    (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ v : ℝ, 0≤v → v≤1 → F X v ≤ 8*v+ε := by
  obtain ⟨N,hn⟩ := exists_nat_gt (16/ε)
  have hr : (0:ℝ) < N := lt_trans (by positivity : (0:ℝ)<16/ε) hn
  have prec : 8/(N:ℝ) ≤ ε/2 := by
    have q := (div_lt_iff₀ pos).mp hn
    apply (div_le_iff₀ hr).mpr
    linarith [mul_comm (N:ℝ) ε]
  have all : ∀ᶠ X : ℕ in atTop, ∀ i : Fin (N+1),
      F X ((i.val+1:ℝ)/N) ≤ 8*((i.val+1:ℝ)/N) + ε/2 :=
    eventually_all.mpr fun i => bounds _ (by positivity) _ (by positivity)
  filter_upwards [all] with X grid v lo hi
  let j := ⌊v*N⌋₊
  have vN : 0 ≤ v*N := by positivity
  have fl : (j:ℝ) ≤ v*N := Nat.floor_le vN
  have up : v*N < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have jR : (j:ℝ) ≤ N := fl.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) hr.le])
  have je : j ≤ N := by exact_mod_cast jR
  have sample := grid ⟨j,by omega⟩
  have vv : v ≤ ((j:ℝ)+1)/N := (le_div_iff₀ hr).mpr up.le
  have vv' : ((j:ℝ)+1)/N ≤ v+1/N := by
    rw [div_le_iff₀ hr]
    field_simp
    <;> nlinarith
  have order := mono X vv
  change F X (((j:ℝ)+1)/N) ≤ 8*(((j:ℝ)+1)/N) + ε/2 at sample
  have step : 8*(1/(N:ℝ)) ≤ ε/2 := by simpa only [mul_one_div] using prec
  linarith only [order,sample,vv',step]
end
end PrimePairUpperBound

namespace PublishedPairSieve
open Filter Finset WindowPairWeights PrimePairIntegration PrimePairUpperBound
open scoped Classical
noncomputable section

def primeSet (X : ℕ) := (range X).filter Nat.Prime
def close (X : ℕ) (t : ℝ) :=
  ((primeSet X).powersetCard 2).filter fun s => (span s:ℝ) ≤ t

theorem window_card {X m : ℕ} (endpt : m<X) (h : ℕ) :
    (window (primeSet X) h m).card = Nat.primeCounting m-Nat.count Nat.Prime (m+1-h) := by
  have eq : window (primeSet X) h m = primeSet (m+1) \ primeSet (m+1-h) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    change (p ∈ (primeSet X).filter (fun q => q ≤ m ∧ m < q+h)) ↔ _
    simp only [Finset.mem_filter,primeSet,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,pp⟩,le,lt⟩
      refine ⟨⟨by omega,pp⟩,?_⟩
      rintro ⟨bad,_⟩
      omega
    · rintro ⟨⟨upper,pp⟩,lower⟩
      exact ⟨⟨by omega,pp⟩,by omega,by by_contra! hh; exact lower ⟨by omega,pp⟩⟩
  have sub : primeSet (m+1-h) ⊆ primeSet (m+1) := by
    intro p hp
    obtain ⟨bound,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp bound).trans_le (Nat.sub_le _ _)),pp⟩
  rw [eq,card_sdiff_of_subset sub]
  change _ = Nat.count Nat.Prime (m+1) - Nat.count Nat.Prime (m+1-h)
  simp only [Nat.count_eq_card_filter_range,primeSet]

theorem from_close_pairs
    (published : ∀ t : ℝ, 0<t → ∀ ε : ℝ, 0<ε → ∀ᶠ X : ℕ in atTop,
      ((close X (t*Real.log X)).card : ℝ)*Real.log X/X ≤ 8*t+ε)
    (ε : ℝ) (ep : 0<ε) : ∀ᶠ X : ℕ in atTop,
    ((∑ m ∈ range X, (Nat.primeCounting m -
      Nat.count Nat.Prime (m+1-⌊Real.log (X:ℝ)/16⌋₊)).choose 2 : ℕ) : ℝ) ≤ (1/64+ε)*X := by
  let F := fun (X:ℕ) (v:ℝ) => ((close X (v*Real.log X)).card:ℝ)*Real.log X/X
  have monotone (X : ℕ) : Monotone (F X) := by
    intro u v uv
    have nonneg : 0 ≤ Real.log (X:ℝ) := by
      by_cases z : X=0
      · simp [z]
      · apply Real.log_nonneg; exact_mod_cast (show 1≤X by omega)
    have subsets : close X (u*Real.log X) ⊆ close X (v*Real.log X) := by
      intro s hs
      obtain ⟨base,h⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨base,h.trans (mul_le_mul_of_nonneg_right uv nonneg)⟩
    have cc : ((close X (u*Real.log X)).card:ℝ) ≤ (close X (v*Real.log X)).card := by
      exact_mod_cast Finset.card_le_card subsets
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cc nonneg) (by positivity)
  have grid := uniformize F monotone published ε ep
  have logs : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grid,logs.eventually_gt_atTop 1,eventually_ge_atTop 2] with X g lg xp
  let L := Real.log (X:ℝ)
  let h : ℕ := ⌊L/16⌋₊
  have lpos : 0<L := by dsimp [L]; linarith
  have xpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have cut : (h:ℝ) ≤ L/16 := Nat.floor_le (by positivity)
  have bound (j : ℕ) (lt : j<h) :
      (((((primeSet X).powersetCard 2).filter (fun d => span d ≤ j)).card:ℕ):ℝ) ≤
      (8*(X:ℝ)/L^2)*j+ε*X/L := by
    have jl : (j:ℝ)≤h := by exact_mod_cast lt.le
    have small : (j:ℝ)/L ≤ 1 := (div_le_iff₀ lpos).mpr (by linarith)
    have u := g ((j:ℝ)/L) (by positivity) small
    change ((close X (((j:ℝ)/L)*L)).card:ℝ)*L/X ≤ 8*((j:ℝ)/L)+ε at u
    rw [div_mul_cancel₀ _ lpos.ne'] at u
    have identical : close X (j:ℝ) = ((primeSet X).powersetCard 2).filter (fun d => span d ≤ j) := by
      ext d; simp [close]
    rw [identical,div_le_iff₀ xpos] at u
    field_simp [lpos.ne'] at u ⊢
    nlinarith [mul_le_mul_of_nonneg_right u lpos.le]
  have integral := sieve_constant ((primeSet X).powersetCard 2) span h xpos.le lpos ep.le cut bound
  have mass := pair_bound (primeSet X) h X
  have numer := Finset.sum_congr (s₁:=range X) (s₂:=range X) rfl (fun m hm =>
    congrArg (fun v : ℕ => v.choose 2) (window_card (mem_range.mp hm) h))
  rw [numer] at mass
  have realMass := (Nat.cast_le (α:=ℝ)).mpr mass
  refine realMass.trans (integral.trans ?_)
  nlinarith [mul_nonneg ep.le xpos.le]

end
end PublishedPairSieve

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

namespace A057811Published
open Filter
open scoped Topology Classical
noncomputable section

/-- The registered result from the three unconditional published estimates. -/
theorem from_published
    (pnt : Tendsto (fun X : ℕ => (Nat.count Nat.Prime X : ℝ)*Real.log X/X) atTop (𝓝 1))
    (pairs : ∀ t : ℝ, 0<t → ∀ ε : ℝ, 0<ε → ∀ᶠ X : ℕ in atTop,
      ((PublishedPairSieve.close X (t*Real.log X)).card : ℝ)*Real.log X/X ≤ 8*t+ε)
    (clusters : ∃ lam c : ℝ, 0<lam ∧ lam ≤ 1/32 ∧ 0<c ∧
      ∀ᶠ Y : ℕ in atTop, c*Y ≤ ((ThreePrimeWindows.short lam Y).card:ℝ)) :
    type_of% @OMA.S_oeis_a057811.main := by
  apply IndexDensityDeduction.main
  · exact PrimeWindowMass.from_pnt pnt
  · exact PublishedPairSieve.from_close_pairs pairs
  · obtain ⟨lam,c,lp,ls,cp,hs⟩ := clusters
    obtain ⟨δ,positive,windows⟩ := ThreePrimeWindows.transfer lam c lp ls cp hs
    refine ⟨δ,positive,?_⟩
    filter_upwards [windows] with X bound
    simpa only [ThreePrimeWindows.windows,Finset.card_filter] using bound

end
end A057811Published
#print axioms A057811Published.from_published
