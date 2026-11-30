import OMAStatements.S_oeis_a192821
import PrimeNumberTheoremAnd.Consequences


/-! Paksoy's level-two density and the dyadic consequence of the prime
number theorem imply Noe's upper bound for level three. -/

namespace OMA.R_oeis_a192821_R1
open Nat Filter OMA.S_oeis_a192821
open scoped Classical

/-- The level-two density theorem of Paksoy, Corollary 5 (arXiv:1210.6991). -/
def H1 : Prop := Tendsto (fun x : ℕ =>
    (((Finset.Ioc 0 x).filter (IsValue R2)).card : ℝ) / primeCounting x)
    atTop (nhds (1/4 : ℝ))

/-- The dyadic consequence of the prime number theorem. -/
def H2 : Prop := Tendsto (fun x : ℕ => (primeCounting (x/2) : ℝ) / primeCounting x)
    atTop (nhds (1/2 : ℝ))

lemma count_split (S : ℕ → Prop) (x : ℕ) :
    ((Finset.Ioc 0 (x/2)).filter S).card + cnt S x =
    ((Finset.Ioc 0 x).filter S).card := by
  classical
  unfold cnt
  have d : Disjoint ((Finset.Ioc 0 (x/2)).filter S) ((Finset.Ioc (x/2) x).filter S) := by
    rw [Finset.disjoint_left]
    intro y h g
    have s := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2
    have t := (Finset.mem_Ioc.mp (Finset.mem_filter.mp g).1).1
    omega
  rw [← Finset.card_union_of_disjoint d,← Finset.filter_union,
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)]

lemma dyadic_window_limit (density : H1) (dyadic : H2) :
    Tendsto (fun x : ℕ => (cnt (IsValue R2) x : ℝ)/primeCounting x) atTop
      (nhds (1/8 : ℝ)) := by
  have half : Tendsto (fun x : ℕ => x/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun n => ⟨2*n,fun x hx => by omega⟩
  have pos : ∀ᶠ x : ℕ in atTop, 0<primeCounting (x/2) :=
    ((Nat.tendsto_primeCounting.comp half).eventually_ge_atTop 1)
  have limits := density.sub ((density.comp half).mul dyadic)
  rw [show (1:ℝ)/4-1/4*(1/2)=1/8 by norm_num] at limits
  apply limits.congr'
  filter_upwards [pos] with x hx
  have h := count_split (IsValue R2) x
  have hreal : ((((Finset.Ioc 0 (x/2)).filter (IsValue R2)).card : ℕ) : ℝ)
      + cnt (IsValue R2) x = (((Finset.Ioc 0 x).filter (IsValue R2)).card : ℕ) := by
    exact_mod_cast h
  have hp : 0 < (primeCounting (x/2) : ℝ) := by exact_mod_cast hx
  have hn : 0 < (primeCounting x : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hx (monotone_primeCounting (Nat.div_le_self _ _))
  dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  linarith

lemma count_lower (density : H1) (dyadic : H2) :
    ∀ᶠ x : ℕ in atTop, 2299*primeCounting x ≤ 20000*cnt (IsValue R2) x := by
  have h := (tendsto_order.mp (dyadic_window_limit density dyadic)).1 ((2299:ℝ)/20000)
    (show (2299:ℝ)/20000<1/8 by norm_num)
  filter_upwards [h,Nat.tendsto_primeCounting.eventually_ge_atTop 1] with x hx hp
  have hp' : 0<(primeCounting x : ℝ) := by exact_mod_cast hp
  have h' := (lt_div_iff₀ hp').mp hx
  have : (2299:ℝ)*primeCounting x ≤ 20000*(cnt (IsValue R2) x : ℝ) := by linarith
  exact_mod_cast this

/-- If every sufficiently late dyadic window has more than π(x)/9 members,
the least permanent threshold has prime index at most 9n. -/
lemma threshold_bound (S : ℕ → Prop)
    (window : ∀ᶠ x : ℕ in atTop, 2299*primeCounting x ≤ 20000*cnt S x) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∃ m : ℕ, IsLeast (Thresholds S n) m ∧ primeCounting m < 10*n := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp window
  refine ⟨primeCounting X+1, ?_⟩
  intro n hn
  obtain ⟨b, hb⟩ := Nat.surjective_primeCounting (9*n)
  have xb : X≤b := by
    by_contra! h
    have := monotone_primeCounting h.le
    omega
  have threshold : b∈Thresholds S n := by
    intro y hy
    have := hX y (xb.trans hy)
    have := monotone_primeCounting hy
    omega
  refine ⟨sInf (Thresholds S n), ⟨Nat.sInf_mem ⟨b,threshold⟩,fun _ h => Nat.sInf_le h⟩, ?_⟩
  have := monotone_primeCounting (Nat.sInf_le threshold)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192821.main := by
  intro density dyadic
  exact threshold_bound _ (count_lower density dyadic)

end OMA.R_oeis_a192821_R1


namespace DerivedRamanujan
open Nat Filter OMA.S_oeis_a192821 OMA.R_oeis_a192821_R1
open scoped Classical

noncomputable def pref (S : ℕ → Prop) (x : ℕ) :=
  ((Finset.Ioc 0 x).filter S).card

lemma one_step (S : ℕ → Prop) (x : ℕ) : cnt S (x+1) ≤ cnt S x + 1 := by
  classical
  let f := fun t : ℕ => (Finset.Ioc (t/2) t).filter S
  have sub : f (x+1) ⊆ insert (x+1) (f x) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨interval,s⟩
    rcases Finset.mem_Ioc.mp interval with ⟨lo,hi⟩
    by_cases h : y=x+1
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,s⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

lemma thresholds_nonempty {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (n : ℕ) :
    (Thresholds S n).Nonempty := eventually_atTop.mp (hu.eventually_ge_atTop n)

lemma thr_le_iff {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (x n : ℕ) :
    thr S n ≤ x ↔ ∀ y≥x, n≤cnt S y := by
  constructor
  · intro hx y hy
    exact Nat.sInf_mem (thresholds_nonempty hu n) y (hx.trans hy)
  · exact fun hx => Nat.sInf_le (show x ∈ Thresholds S n from hx)

lemma attained {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (n : ℕ) (hn : 1≤n) :
    0<thr S n ∧ cnt S (thr S n)=n := by
  have tr := Nat.sInf_mem (thresholds_nonempty hu n)
  change thr S n ∈ Thresholds S n at tr
  have val := tr _ le_rfl
  have zero : cnt S 0=0 := by simp [cnt]
  have pos : 0<thr S n := by
    by_contra! h
    have he : thr S n=0 := by omega
    rw [he,zero] at val
    omega
  have prev : cnt S (thr S n-1)<n := by
    by_contra! h
    have before : thr S n ≤ thr S n-1 := (thr_le_iff hu _ _).mpr (by
      intro y hy
      by_cases h' : y=thr S n-1
      · simpa only [h'] using h
      · exact tr y (by omega))
    omega
  have step := one_step S (thr S n-1)
  rw [Nat.sub_add_cancel pos] at step
  exact ⟨pos,by omega⟩

lemma prefix_ge {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (x n : ℕ)
    (tail_bound : ∀ y≥x,n≤cnt S y) : n≤pref (IsValue (thr S)) x := by
  classical
  have maps : Set.MapsTo (thr S) (Finset.Ioc 0 n : Finset ℕ)
      ((Finset.Ioc 0 x).filter (IsValue (thr S))) := by
    intro j hj
    rcases Finset.mem_Ioc.mp hj with ⟨j0,jn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(attained hu j j0).1,
      (thr_le_iff hu _ _).mpr (fun y hy => jn.trans (tail_bound y hy))⟩,⟨j,j0,rfl⟩⟩
  have inj : Set.InjOn (thr S) (Finset.Ioc 0 n : Finset ℕ) := by
    intro j hj k hk h
    have a := (attained hu j (Finset.mem_Ioc.mp hj).1).2
    have b := (attained hu k (Finset.mem_Ioc.mp hk).1).2
    rw [h] at a
    omega
  simpa [pref] using Finset.card_le_card_of_injOn _ maps inj

lemma prefix_le {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (x y : ℕ) (hxy : x≤y) :
    pref (IsValue (thr S)) x≤cnt S y := by
  classical
  have sub : (Finset.Ioc 0 x).filter (IsValue (thr S)) ⊆
      (Finset.Ioc 0 (cnt S y)).image (thr S) := by
    intro v hv
    obtain ⟨hx,⟨j,hj,rfl⟩⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨hj,
      ((thr_le_iff hu _ _).mp (Finset.mem_Ioc.mp hx).2) y hxy⟩,rfl⟩
  simpa [pref] using (Finset.card_le_card sub).trans Finset.card_image_le

/-- Exact all-level counting formula: the number of permanent thresholds already
seen equals the smallest dyadic window count in the entire remaining tail. -/
theorem prefix_eq_tail_min {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) (x : ℕ) :
    IsLeast {v : ℕ | ∃ y≥x,cnt S y=v} (pref (IsValue (thr S)) x) := by
  let T : Set ℕ := {v | ∃ y≥x,cnt S y=v}
  have mem : sInf T∈T := Nat.sInf_mem ⟨cnt S x,x,le_rfl,rfl⟩
  obtain ⟨z,hz,hv⟩ := mem
  have a := prefix_le hu x z hz
  have b := prefix_ge hu x (sInf T) (fun y hy => Nat.sInf_le (show cnt S y∈T from ⟨y,hy,rfl⟩))
  have e : pref (IsValue (thr S)) x = sInf T := by omega
  refine ⟨⟨z,hz,hv.trans e.symm⟩,?_⟩
  rintro u ⟨y,hy,rfl⟩
  exact prefix_le hu x y hy

end DerivedRamanujan


namespace DerivedRamanujan
open Nat Filter OMA.S_oeis_a192821 OMA.R_oeis_a192821_R1
open scoped Classical

lemma unbounded_window {S : ℕ → Prop} {d : ℝ} (hd : 0<d)
    (limit : Tendsto (fun x : ℕ => (cnt S x : ℝ)/primeCounting x) atTop (nhds d)) :
    Tendsto (cnt S) atTop atTop := by
  have pi : Tendsto (fun x : ℕ => (primeCounting x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply (Filter.Tendsto.pos_mul_atTop hd limit pi).congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_ge_atTop 1] with x hx
  change (cnt S x : ℝ)/primeCounting x*primeCounting x=cnt S x
  have h : (0:ℝ)<primeCounting x := by exact_mod_cast hx
  field_simp

lemma transfer_window {S : ℕ → Prop} {d : ℝ} (hd : 0<d)
    (limit : Tendsto (fun x : ℕ => (cnt S x : ℝ)/primeCounting x) atTop (nhds d)) :
    Tendsto (fun x : ℕ => (pref (IsValue (thr S)) x : ℝ)/primeCounting x) atTop (nhds d) := by
  have hu := unbounded_window hd limit
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨X,bound⟩ := eventually_atTop.mp ((tendsto_order.mp limit).1 a ha)
    filter_upwards [eventually_ge_atTop X,Nat.tendsto_primeCounting.eventually_ge_atTop 1] with x hx hp
    obtain ⟨y,hy,he⟩ := (prefix_eq_tail_min hu x).1
    have h := bound y (hx.trans hy)
    change a<(cnt S y : ℝ)/primeCounting y at h
    change a<(pref (IsValue (thr S)) x : ℝ)/primeCounting x
    rw [← he]
    apply h.trans_le
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp)
    exact_mod_cast monotone_primeCounting hy
  · intro b hb
    filter_upwards [(tendsto_order.mp limit).2 b hb] with x hx
    change (pref (IsValue (thr S)) x : ℝ)/primeCounting x<b
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast prefix_le hu x x le_rfl) (by positivity)) hx

lemma one_level {S : ℕ → Prop} {d : ℝ} (hd : 0<d) (dyadic : H2)
    (density : Tendsto (fun x : ℕ => (pref S x : ℝ)/primeCounting x) atTop (nhds d)) :
    Tendsto (fun x : ℕ => (pref (IsValue (thr S)) x : ℝ)/primeCounting x) atTop (nhds (d/2)) := by
  apply transfer_window (half_pos hd)
  have half : Tendsto (fun x : ℕ => x/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun n => ⟨2*n,fun x hx => by omega⟩
  have limits := density.sub ((density.comp half).mul dyadic)
  rw [show d-d*(1/2)=d/2 by ring] at limits
  apply limits.congr'
  filter_upwards [(Nat.tendsto_primeCounting.comp half).eventually_ge_atTop 1] with x hx
  have hreal : (pref S (x/2) : ℝ) + cnt S x = pref S x := by exact_mod_cast count_split S x
  have hp : (0:ℝ)<primeCounting (x/2) := by exact_mod_cast hx
  have hn : (0:ℝ)<primeCounting x := by
    exact_mod_cast lt_of_lt_of_le hx (monotone_primeCounting (Nat.div_le_self _ _))
  dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  linarith

lemma pref_prime (x : ℕ) : pref Nat.Prime x = primeCounting x := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  unfold pref
  congr 1
  ext y
  simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, h⟩,hp⟩
    exact ⟨h,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨hp.pos,h⟩,hp⟩

lemma level_two_from_dyadic (dyadic : H2) : H1 := by
  have base : Tendsto (fun x : ℕ => (pref Nat.Prime x : ℝ)/primeCounting x) atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Nat.tendsto_primeCounting.eventually_ge_atTop 1] with x hx
    have h : (primeCounting x : ℝ)≠0 := by exact_mod_cast (show primeCounting x≠0 by omega)
    simp [pref_prime,h]
  have first := one_level (by norm_num : (0:ℝ)<1) dyadic base
  have second := one_level (by norm_num : (0:ℝ)<1/2) dyadic first
  rw [show (1:ℝ)/2/2=1/4 by norm_num] at second
  exact second

theorem noe_from_dyadic (dyadic : H2) : type_of% @OMA.S_oeis_a192821.main :=
  OMA.R_oeis_a192821_R1.main (level_two_from_dyadic dyadic) dyadic

lemma thr_tendsto {S : ℕ → Prop} (hu : Tendsto (cnt S) atTop atTop) :
    Tendsto (thr S) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b+1,fun n hn => ?_⟩
  have hn' := (attained hu n (by omega)).2
  have le : cnt S (thr S n) ≤ thr S n := by
    classical
    unfold cnt
    apply (Finset.card_filter_le _ _).trans
    simp
  omega

lemma prime_index_limit {S : ℕ → Prop} {d : ℝ} (hd : 0<d)
    (limit : Tendsto (fun x : ℕ => (cnt S x : ℝ)/primeCounting x) atTop (nhds d)) :
    Tendsto (fun n : ℕ => (primeCounting (thr S n) : ℝ)/n) atTop (nhds d⁻¹) := by
  have hu := unbounded_window hd limit
  have h := ((transfer_window hd limit).comp (thr_tendsto hu)).inv₀ hd.ne'
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have val := (attained hu n hn).2
  have ub := prefix_le hu (thr S n) (thr S n) le_rfl
  have lb := prefix_ge hu (thr S n) n ((thr_le_iff hu _ _).mp le_rfl)
  have eq : pref (IsValue (thr S)) (thr S n) = n := by omega
  dsimp only [Function.comp_apply,Pi.inv_apply]
  rw [eq,inv_div]

theorem sharp_third (dyadic : H2) :
    Tendsto (fun n : ℕ => (primeCounting (thr (IsValue R2) n) : ℝ)/n) atTop (nhds 8) := by
  have h := prime_index_limit (by norm_num : (0:ℝ)<1/8)
    (dyadic_window_limit (level_two_from_dyadic dyadic) dyadic)
  simpa using h

end DerivedRamanujan


namespace DerivedRamanujan
open Nat Filter Real Asymptotics OMA.S_oeis_a192821 OMA.R_oeis_a192821_R1

/-- The conventional real-variable prime number theorem gives the dyadic law
for natural indices, including the floor in the half-sized argument. -/
theorem dyadic_of_pnt (pnt : (fun x : ℝ => (primeCounting ⌊x⌋₊ : ℝ))
    ~[atTop] (fun x : ℝ => x / Real.log x)) : H2 := by
  have nz : ∀ᶠ x : ℝ in atTop, (x / Real.log x)≠0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have p := (isEquivalent_iff_tendsto_one nz).mp pnt
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have half : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop := nat.atTop_div_const (by norm_num)
  have l := (p.comp half).div (p.comp nat) (by norm_num)
  have logpart : Tendsto (fun n : ℕ => 1 - Real.log 2 / Real.log n) atTop (nhds (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1 : ℝ))).sub
      ((Real.tendsto_log_atTop.comp nat).const_div_atTop (Real.log 2))
  have result := (l.div logpart (by norm_num)).div_const 2
  norm_num at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop 4,Nat.tendsto_primeCounting.eventually_ge_atTop 1] with n hn hc
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have h2 : 1 < (n:ℝ)/2 := by
    have : (4:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hlog := Real.log_pos h1
  have hlog2 := Real.log_pos h2
  have hn0 : (n:ℝ)≠0 := by linarith
  have hp0 : (primeCounting n : ℝ)≠0 := by exact_mod_cast (show primeCounting n≠0 by omega)
  have hdiff : Real.log (n:ℝ)-Real.log 2≠0 := by
    rw [← Real.log_div hn0 (by norm_num)]
    exact hlog2.ne'
  rw [Nat.floor_div_ofNat, Nat.floor_natCast, Real.log_div hn0 (by norm_num)]
  field_simp

end DerivedRamanujan

theorem OMA.solution : type_of% @OMA.S_oeis_a192821.main :=
  DerivedRamanujan.noe_from_dyadic (DerivedRamanujan.dyadic_of_pnt pi_alt')

theorem DerivedRamanujan.third_prime_index_limit :
    Filter.Tendsto (fun n : ℕ =>
      (Nat.primeCounting (OMA.S_oeis_a192821.thr (OMA.S_oeis_a192821.IsValue OMA.S_oeis_a192821.R2) n) : ℝ)/n)
      Filter.atTop (nhds 8) :=
  DerivedRamanujan.sharp_third (DerivedRamanujan.dyadic_of_pnt pi_alt')
