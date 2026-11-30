import CofactorLarge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! A logarithmic lower bound on the total reciprocal of the shifted odd
components, using that every component is one modulo six when three is absent. -/
namespace UnitaryResearch.CofactorLogLoss
open Nat Finset UnitaryResearch.ComponentModel
set_option maxHeartbeats 2200000
theorem six {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (hp : p∈O n) :
    1≤X n p/6 ∧ X n p=6*(X n p/6)+1 := by
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase hp)
  have a : ¬3∣X n p := fun h => no3 ((Nat.prime_three.dvd_of_dvd_pow h).trans (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp)))
  have b : ¬3∣1+X n p := fun h => no3 ((Nat.prime_three.dvd_mul.mp (h.trans (SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hp)))).resolve_left (by decide))
  obtain ⟨u,hu⟩ : Odd (X n p) := (pp.odd_of_ne_two (ne_of_mem_erase hp)).pow
  have low:=Nat.le_self_pow (by omega : n.factorization p≠0) p
  change p≤X n p at low
  have :=pp.two_le
  have rem:=Nat.mod_lt (X n p) (by decide : 0<6)
  have dec:=Nat.div_add_mod (X n p) 6
  generalize eq : X n p%6=r at rem dec
  interval_cases r <;> omega

theorem series (T : Finset ℕ) (pos : ∀ j∈T,1≤j) :
    ∑j∈T,(1:ℝ)/(j*(j+1))≤1 := by
  let v (j : ℕ) : ℝ:=1/((j+1)*(j+2))
  have rem (m : ℕ) : ∑j∈range m,v j=1-1/(m+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,ih]
      dsimp [v]
      push_cast
      field_simp
      <;> ring
  let idx (j : ℕ):=j-1
  have inj : Set.InjOn idx (T:Set ℕ) := by
    intro a ha b hb eq;change a-1=b-1 at eq;have :=pos a ha;have :=pos b hb;omega
  have eq j (hj : j∈T) : (1:ℝ)/(j*(j+1))=v (idx j) := by
    dsimp [idx,v];rw [Nat.cast_sub (pos j hj)];push_cast;ring
  rw [sum_congr rfl eq,←sum_image inj]
  have inc : T.image idx⊆range (T.sup idx+1) := by
    intro z hz;obtain ⟨j,hj,rfl⟩:=mem_image.mp hz;exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))
  have b:=sum_le_sum_of_subset_of_nonneg (f:=v) inc (fun _ _ _ => by dsimp [v];positivity)
  rw [rem] at b
  linarith [show (0:ℝ)≤1/(((T.sup idx+1:ℕ):ℝ)+1) by positivity]

theorem errors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    ∑p∈O n,(1:ℝ)/((X n p:ℝ)*(1+X n p))≤1/24 := by
  let j (p : ℕ):=X n p/6
  have inj : Set.InjOn j (O n:Set ℕ) := by
    intro p hp q hq e
    apply ComponentModel.inject hp hq
    have a:=(six hn no3 hp).2;have b:=(six hn no3 hq).2;change X n p/6=X n q/6 at e;omega
  have one p (hp : p∈O n) := (six hn no3 hp).1
  have pos : ∀ z∈(O n).image j,1≤z := by intro z hz;obtain ⟨p,hp,rfl⟩:=mem_image.mp hz;exact one p hp
  have per p (hp : p∈O n) : (1:ℝ)/((X n p:ℝ)*(1+X n p))≤(1/24)*((1:ℝ)/(j p*(j p+1))) := by
    have jp : (1:ℝ)≤j p := by exact_mod_cast one p hp
    have eq : (X n p:ℝ)=6*(j p)+1 := by exact_mod_cast (six hn no3 hp).2
    rw [eq];field_simp
    nlinarith [sq_nonneg ((j p:ℝ)-1)]
  have total:=sum_le_sum per
  rw [←mul_sum,←sum_image (f:=fun z : ℕ => (1:ℝ)/(z*(z+1))) inj] at total
  linarith [series _ pos]

theorem trapezoid {x : ℝ} (xp : 0<x) :
    Real.log (1+1/x)≤1/(1+x)+(1/2)*(1/(x*(1+x))) := by
  let z:=1+1/x
  have zg : 1≤z := by dsimp [z];linarith [one_div_pos.mpr xp]
  have zp : 0<z := by linarith
  have a:=Real.self_le_sinh_iff.mpr (Real.log_nonneg zg)
  rw [Real.sinh_eq,Real.exp_log zp,Real.exp_neg,Real.exp_log zp] at a
  refine a.trans (le_of_eq ?_)
  dsimp [z]
  field_simp
  <;> ring

theorem lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (2/3:ℚ)<∑ p∈O n,(1:ℚ)/(1+X n p) := by
  let g (p : ℕ) : ℝ:=1+1/(X n p:ℝ)
  have xp p (hp : p∈O n) : (0:ℝ)<X n p := by exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos (n.factorization p))
  have eq:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have weight : (1+1/(2:ℝ)^n.factorization 2)*(∏ p∈O n,g p)=2 := by
    have cast:=congrArg (fun t : ℚ => (t:ℝ)) eq
    push_cast at cast;simpa only [g,O,X,Nat.cast_pow] using cast
  have log:=congrArg Real.log weight
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun _ _ => by dsimp [g];positivity)),Real.log_prod (fun _ _ => by dsimp [g];positivity)] at log
  have odd:=sum_le_sum (fun p hp => trapezoid (xp p hp))
  rw [sum_add_distrib,←mul_sum] at odd
  change ∑p∈O n,Real.log (g p)≤_ at odd
  have bin:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(2:ℝ)^n.factorization 2 by positivity)
  have low:=(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.valuation_and_size_lower_bounds hn no3).1
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at low
  have pw : (1024:ℝ)≤2^n.factorization 2 := calc _=(2:ℝ)^10 := by norm_num
                                                   _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
  have inv:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1024) pw
  have result : (2/3:ℝ)<∑p∈O n,(1:ℝ)/(1+X n p) := by linarith only [errors hn no3,odd,log,bin,inv,Real.log_two_gt_d9]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  exact result
#print axioms lower
end UnitaryResearch.CofactorLogLoss
