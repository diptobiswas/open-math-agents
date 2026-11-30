import CofactorWindow
/-! The product of the odd shifts at primes outside the cofactor is
bounded by the binary shifts at primes inside it, independently of all
odd multiplicities. -/
namespace UnitaryResearch.CofactorOutsideBudget
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 2000000
def outer (n : ℕ) := O n\(cof n).primeFactors
def innerBits (n : ℕ) := ∑p∈(cof n).primeFactors,v n p
theorem low_out {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : outer n⊆low n := by
  intro p hp;obtain ⟨op,out⟩:=mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨op,fun h => out (base hn h)⟩

theorem outer_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈outer n,oddShift n p)≤2^innerBits n := by
  let S:=(cof n).primeFactors
  let D:=∏p∈S,oddShift n p
  let Q:=∏p∈S,X n p
  have inc : S⊆O n := fun _ hp => CofactorPairModel.base hn hp
  have kp:=positive n
  have ex:=(Nat.factorization_le_iff_dvd kp.ne' hn.2.ne').mpr (CofactorPairModel.cof_dvd hn)
  have dvd : cof n∣Q := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization kp.ne']
    exact prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (ex p))
  have qp : 0<Q := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have dp : 0<D := prod_pos (fun p _ => shift_pos n p)
  have drain : (∏p∈outer n,oddShift n p)*D=cof n := prod_sdiff inc
  have supply : 2^innerBits n*D=∏p∈S,(1+X n p) := by
    unfold innerBits;rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
    exact prod_congr rfl (fun p _ => Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2)
  have cap : Q≤∏p∈S,(1+X n p) := prod_le_prod' (fun p _ => by omega)
  exact Nat.le_of_mul_le_mul_right (drain.le.trans ((Nat.le_of_dvd qp dvd).trans (cap.trans supply.ge))) dp

theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2≤2*innerBits n+1 := by
  have low:=CofactorLowProduct.subset_bound (low_out hn)
  rw [prod_pow_eq_pow_sum] at low
  have d:=outer_mass hn
  have ig : (∑p∈outer n,v n p)≤ innerBits n+2 := by
    by_contra! bad
    have big:=Nat.pow_le_pow_right (by decide : 0<2) (show innerBits n+3≤∑p∈outer n,v n p by omega)
    rw [pow_add] at big
    have pos : 0<2^innerBits n := by positivity
    omega
  have s : (cof n).primeFactors⊆O n := fun _ hp => CofactorPairModel.base hn hp
  have dec:=sum_sdiff (f:=v n) s
  change (∑p∈outer n,v n p)+innerBits n=∑p∈O n,v n p at dec
  have bal : (∑p∈O n,v n p)=1+n.factorization 2 := BinarySlack.balance hn
  omega

theorem radical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    9*2^innerBits n≤16*CofactorPolynomial.rad (cof n) := by
  let S:=(cof n).primeFactors
  let H:=high n
  let T:=S\H
  have sub : H⊆S := fun _ h => base hn h
  have hp:=CofactorHighProduct.bound n
  have lo p (h : p∈T) : 2^v n p≤4 := by
    obtain ⟨ps,out⟩:=mem_sdiff.mp h
    have le : v n p≤2 := by by_contra! hi;exact out (mem_filter.mpr ⟨CofactorPairModel.base hn ps,hi⟩)
    exact Nat.pow_le_pow_right (by decide) le
  let U:=T.erase 3
  have plain : (∏p∈U,2^v n p)≤∏p∈U,p := by
    apply prod_le_prod'
    intro p h
    have ht:=mem_of_mem_erase h
    have pr:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp ht).1
    have n2:=ne_of_mem_erase (CofactorPairModel.base hn (mem_sdiff.mp ht).1)
    have n3:=ne_of_mem_erase h
    have :=pr.two_le
    exact (lo p ht).trans (by omega)
  have cor : 3*(∏p∈T,2^v n p)≤4*(∏p∈T,p) := by
    by_cases yes : 3∈T
    · rw [←mul_prod_erase T (fun p => 2^v n p) yes,←mul_prod_erase T (fun p => p) yes]
      change 3*(2^v n 3*(∏p∈U,2^v n p))≤4*(3*(∏p∈U,p))
      have z:=Nat.mul_le_mul (lo 3 yes) plain
      nlinarith only [z]
    · have eq : U=T := erase_eq_of_notMem yes
      rw [eq] at plain
      exact (Nat.mul_le_mul_left 3 plain).trans (Nat.mul_le_mul_right _ (by decide : 3≤4))
  have d1:=prod_sdiff (f:=fun p => 2^v n p) sub
  have d2:=prod_sdiff (f:=id) sub
  change (∏p∈T,2^v n p)*(∏p∈H,2^v n p)=_ at d1
  change (∏p∈T,p)*(∏p∈H,p)=CofactorPolynomial.rad (cof n) at d2
  rw [prod_pow_eq_pow_sum S (v n) 2] at d1
  change _=2^innerBits n at d1
  have h:=Nat.mul_le_mul cor hp
  change (3*(∏p∈T,2^v n p))*(3*(∏p∈H,2^v n p))≤(4*(∏p∈T,p))*(4*(∏p∈H,p)) at h
  nlinarith only [h,d1,d2]
#print axioms outer_mass
#print axioms binary
#print axioms radical
end UnitaryResearch.CofactorOutsideBudget
