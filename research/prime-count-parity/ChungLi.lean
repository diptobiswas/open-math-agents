import Mathlib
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
#print axioms PublishedPairSieve.from_close_pairs
