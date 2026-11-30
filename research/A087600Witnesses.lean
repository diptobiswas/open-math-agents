import OMAStatements.S_oeis_a087600

namespace OMA.A087600Witnesses
open OMA.S_oeis_a087600

theorem nonzero_of_witness (n k : ℕ)
    (lower : 10^(n-1) ≤ triangular k) (upper : triangular k < 10^n)
    (difference : isTriangular (adjacentDifferences (triangular k))) : a n ≠ 0 := by
  have square : 8*triangular k+1=(2*k+1)^2 := by
    unfold triangular
    have dv : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with ev|od
      · exact dvd_mul_of_dvd_left ev.two_dvd _
      · exact dvd_mul_of_dvd_right (by obtain ⟨x,h⟩ := od; exact ⟨x+1,by omega⟩) _
    have h := Nat.div_mul_cancel dv
    nlinarith
  have m : isTriangular (triangular k) := by
    unfold isTriangular
    rw [square,Nat.sqrt_eq']
  have bound : k≤Nat.sqrt (2*10^n) := by
    apply Nat.le_sqrt.mpr
    unfold triangular at upper
    nlinarith [Nat.mod_lt (k*(k+1)) (by decide : 0<2),
      Nat.mod_add_div (k*(k+1)) 2]
  have inside : k ∈ (Finset.range (Nat.sqrt (2*10^n)+1)).filter (fun k =>
      10^(n-1)≤triangular k ∧ triangular k<10^n ∧ inA087597 (triangular k)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lower,upper,m,difference⟩
  have e : triangular k ≤ a n := Finset.le_sup inside
  have : 0 < 10^(n-1) := by positivity
  omega

theorem length_twenty : a 20 ≠ 0 := by
  apply nonzero_of_witness 20 10629020136 (by decide) (by decide)
  change isTriangular (adjacentDifferences 56488034531061239316)
  have e : adjacentDifferences 56488034531061239316 = 1240831122165116625 := by
    decide
  rw [e]
  unfold isTriangular
  rw [show 8*1240831122165116625+1 = 3150658499^2 by decide,Nat.sqrt_eq']

theorem length_twenty_one : a 21 ≠ 0 := by
  apply nonzero_of_witness 21 43086780966 (by decide) (by decide)
  change isTriangular (adjacentDifferences 928235347027573337061)
  have e : adjacentDifferences 928235347027573337061 = 76612213725224004765 := by
    decide
  rw [e]
  unfold isTriangular
  rw [show 8*76612213725224004765+1 = 24756770989^2 by decide,Nat.sqrt_eq']

theorem length_twenty_two : a 22 ≠ 0 := by
  apply nonzero_of_witness 22 66935936095 (by decide) (by decide)
  change isTriangular (adjacentDifferences 2240209770490429892560)
  have e : adjacentDifferences 2240209770490429892560 = 24229207459427117316 := by
    decide
  rw [e]
  unfold isTriangular
  rw [show 8*24229207459427117316+1 = 13922415727^2 by decide,Nat.sqrt_eq']

end OMA.A087600Witnesses
