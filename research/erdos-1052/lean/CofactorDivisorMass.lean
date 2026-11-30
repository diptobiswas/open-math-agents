import CofactorRays
/-! A signed divisor-sum obstruction for a unitary perfect number coprime to three. -/
namespace UnitaryResearch.CofactorDivisorMass
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorRays
set_option maxHeartbeats 2000000
theorem complement (T : Finset ℕ) (f : ℕ→ℚ) (bounds : ∀ p∈T,0≤f p ∧ f p≤1) :
    1-(∑ p∈T,f p)≤∏ p∈T,(1-f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have loc q (hq : q∈T) := bounds q (mem_insert_of_mem hq)
    have hp:=bounds p (mem_insert_self ..)
    have b:=mul_le_mul_of_nonneg_left (ih loc) (sub_nonneg.mpr hp.2)
    have extra:=mul_nonneg hp.1 (sum_nonneg (fun q hq => (loc q hq).1))
    rw [sum_insert out,prod_insert out];linarith
theorem loss {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1:ℚ)/2-1/(2*2^n.factorization 2)≤∑ p∈O n,(1:ℚ)/(1+X n p) := by
  let T:=O n
  let f (p : ℕ) : ℚ:=1/(1+X n p)
  let G (p : ℕ) : ℚ:=1+1/(X n p:ℚ)
  have xp p (hp : p∈T) : (0:ℚ)<X n p := by exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos (n.factorization p))
  have bounds p (hp : p∈T) : 0≤f p ∧ f p≤1 := by
    dsimp [f];constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr;have :=xp p hp;linarith
  have inv : (∏p∈T,(1-f p))*(∏p∈T,G p)=1 := by
    rw [←prod_mul_distrib];apply prod_eq_one
    intro p hp
    dsimp [f,G]
    field_simp [(xp p hp).ne',(by positivity : (1+(X n p:ℚ))≠0)]
    <;> ring
  have weight:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have den : (1+1/(2:ℚ)^n.factorization 2)*(∏p∈T,G p)=2 := by simpa only [T,G,O,X,Nat.cast_pow] using weight
  have eq : (∏p∈T,(1-f p))*2=1+1/(2:ℚ)^n.factorization 2 := by
    calc
      _=(∏p∈T,(1-f p))*((1+1/(2:ℚ)^n.factorization 2)*(∏p∈T,G p)) := congrArg _ den.symm
      _=_ := by rw [←mul_left_comm,inv,mul_one]
  have bound:=complement T f bounds
  change (1:ℚ)/2-1/(2*2^n.factorization 2)≤∑p∈T,f p
  have half : (1:ℚ)/(2*2^n.factorization 2)=(1/2)*(1/2^n.factorization 2) := by ring
  linarith

def fiber (d : ℕ) : ℚ:=4/(3*(2:ℚ)^(start d)*d)
theorem demand {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (1:ℚ)/2-1/(2*2^n.factorization 2)≤∑d∈(cof n).divisors,fiber d := by
  apply (loss hn).trans
  have mp p (hp : p∈O n) : oddShift n p∈(cof n).divisors := Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (oddShift n) hp,(positive n).ne'⟩
  rw [←sum_fiberwise_of_maps_to mp]
  apply sum_le_sum
  intro d hd
  exact ray hn no3 (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (positive n))
def discount (d : ℕ) : ℚ := if d%3=2 then 1/(2*d) else 0
theorem discounted {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (3:ℚ)/2-3/(4*2^n.factorization 2)+(∑d∈(cof n).divisors,discount d)≤∑d∈(cof n).divisors,(1:ℚ)/d := by
  let D:=(cof n).divisors
  have one : 1∈D := Nat.mem_divisors.mpr ⟨one_dvd _,(positive n).ne'⟩
  have h:=demand hn no3
  change _≤∑ d∈D,fiber d at h
  rw [←add_sum_erase _ _ one,show fiber 1=1/6 by norm_num [fiber,start]] at h
  have bound:=sum_le_sum (s:=D.erase 1) (f:=fun d => (3/2:ℚ)*fiber d+discount d) (g:=fun d => (1:ℚ)/d) (fun d hd => by
    have ne:=ne_of_mem_erase hd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)) (positive n)
    unfold fiber start discount
    rw [if_neg ne]
    split <;> split <;> (try omega) <;> norm_num <;> field_simp <;> linarith)
  rw [sum_add_distrib,←mul_sum] at bound
  change _+ (∑ d∈D,discount d)≤∑ d∈D,(1:ℚ)/d
  rw [←add_sum_erase _ discount one,←add_sum_erase D (fun d => (1:ℚ)/d) one,show discount 1=0 by decide +kernel,zero_add]
  simp only [Nat.cast_one,div_one]
  have half : (1:ℚ)/(2*2^n.factorization 2)=(1/2)*(1/2^n.factorization 2) := by ring
  have quarter : (3:ℚ)/(4*2^n.factorization 2)=(3/4)*(1/2^n.factorization 2) := by ring
  linarith only [h,bound,half,quarter]
theorem coarse {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (3:ℚ)/2-3/(4*2^n.factorization 2)≤∑d∈(cof n).divisors,(1:ℚ)/d := by
  have h:=discounted hn no3
  have pos : 0≤∑d∈(cof n).divisors,discount d := sum_nonneg (fun d _ => by unfold discount;split <;> positivity)
  linarith
#print axioms demand
#print axioms discounted
end UnitaryResearch.CofactorDivisorMass
