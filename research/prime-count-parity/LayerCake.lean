import Mathlib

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
#print axioms PrimePairIntegration.integrate_affine
#print axioms PrimePairIntegration.sieve_constant
