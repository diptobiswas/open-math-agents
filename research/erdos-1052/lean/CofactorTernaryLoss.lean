import CofactorTernary
namespace UnitaryResearch.CofactorTernaryLoss
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTernary
set_option maxHeartbeats 1900000
theorem errors {n : ℕ} (no : ¬3∣cof n) :
    ∑p∈away n,(1:ℝ)/((X n p:ℝ)*(1+X n p))≤1/24 := by
  let j (p : ℕ):=X n p/6
  have inj : Set.InjOn j (away n:Set ℕ) := by
    intro p hp q hq e
    apply ComponentModel.inject (mem_of_mem_erase hp) (mem_of_mem_erase hq)
    have a:=(six no hp).2;have b:=(six no hq).2;change X n p/6=X n q/6 at e;omega
  have one p (hp : p∈away n) := (six no hp).1
  have pos : ∀ z∈(away n).image j,1≤z := by intro z hz;obtain ⟨p,hp,rfl⟩:=mem_image.mp hz;exact one p hp
  have per p (hp : p∈away n) : (1:ℝ)/((X n p:ℝ)*(1+X n p))≤(1/24)*((1:ℝ)/(j p*(j p+1))) := by
    have jp : (1:ℝ)≤j p := by exact_mod_cast one p hp
    have eq : (X n p:ℝ)=6*(j p)+1 := by exact_mod_cast (six no hp).2
    rw [eq];field_simp
    nlinarith [sq_nonneg ((j p:ℝ)-1)]
  have total:=sum_le_sum per
  rw [←mul_sum,←sum_image (f:=fun z : ℕ => (1:ℝ)/(z*(z+1))) inj] at total
  linarith [CofactorLogLoss.series _ pos]


theorem lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yes : 3∣n) (no : ¬3∣cof n)
    (ag : 8≤n.factorization 2) : (3/8:ℚ)<∑p∈away n,(1:ℚ)/(1+X n p) := by
  let g (p : ℕ) : ℝ:=1+1/(X n p:ℝ)
  have xp p (hp : p∈O n) : (0:ℝ)<X n p := by exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos (n.factorization p))
  have t : 3∈O n := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,yes,hn.2.ne'⟩⟩
  have eq:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have weight : (1+1/(2:ℝ)^n.factorization 2)*(∏p∈O n,g p)=2 := by
    have e:=congrArg (fun x : ℚ => (x:ℝ)) eq
    push_cast at e;simpa only [g,O,X,Nat.cast_pow] using e
  have log:=congrArg Real.log weight
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun _ _ => by dsimp [g];positivity)),Real.log_prod (fun _ _ => by dsimp [g];positivity),←add_sum_erase _ _ t] at log
  change _+(Real.log (g 3)+∑p∈away n,Real.log (g p))=Real.log 2 at log
  have odd:=sum_le_sum (s:=away n) (fun p hp => CofactorLogLoss.trapezoid (xp p (mem_of_mem_erase hp)))
  rw [sum_add_distrib,←mul_sum] at odd
  change ∑p∈away n,Real.log (g p)≤_ at odd
  have pow : (3:ℝ)≤X n 3 := by exact_mod_cast (Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase t);omega : n.factorization 3≠0) 3)
  have small : g 3≤4/3 := by dsimp [g];linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) pow]
  have log3:=Real.log_le_log (by dsimp [g];positivity : 0<g 3) small
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow] at log3
  norm_num only [Nat.cast_ofNat] at log3
  have bin:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(2:ℝ)^n.factorization 2 by positivity)
  have pw : (256:ℝ)≤2^n.factorization 2 := calc _=(2:ℝ)^8 := by norm_num
                                                  _≤_ := pow_le_pow_right₀ (by norm_num) ag
  have inv:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<256) pw
  have result : (3/8:ℝ)<∑p∈away n,(1:ℝ)/(1+X n p) := by linarith only [errors no,odd,log,bin,inv,log3,Real.log_two_lt_d9,Real.log_three_gt_d9]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast;exact result
#print axioms lower
end UnitaryResearch.CofactorTernaryLoss
