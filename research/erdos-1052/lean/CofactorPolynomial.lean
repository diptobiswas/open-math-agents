import CofactorHighProduct
import CofactorLowProduct
import CofactorEntropy
import CofactorQuartic
/-! A polynomial bound in k and its radical, and a uniform asymptotic
exponent tending to three. -/
namespace UnitaryResearch.CofactorPolynomial
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 1900000
def rad (k : ℕ) := ∏p∈k.primeFactors,p
theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    9*2^n.factorization 2≤32*cof n*rad (cof n) := by
  let H:=high n
  let T:=low n
  let a:=n.factorization 2
  let k:=cof n
  have inc : H⊆O n := filter_subset ..
  have hin : H⊆k.primeFactors := fun _ hp => base hn hp
  have rpos : 0<rad k := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have lim:=Nat.le_of_dvd rpos (prod_dvd_prod_of_subset H k.primeFactors id hin)
  have dl:=Nat.le_of_dvd (positive n) (prod_dvd_prod_of_subset T (O n) (oddShift n) sdiff_subset)
  have lowBound:=CofactorLowProduct.bound n
  have hiBound:=CofactorHighProduct.bound n
  have total:=Nat.mul_le_mul (lowBound.trans (Nat.mul_le_mul_left 16 dl)) (hiBound.trans (Nat.mul_le_mul_left 4 lim))
  have dec:=prod_sdiff (f:=fun p => 2^v n p) inc
  change (∏p∈T,2^v n p)*(∏p∈H,2^v n p)=∏p∈O n,2^v n p at dec
  rw [prod_pow_eq_pow_sum (O n) (v n) 2] at dec
  have bal : (∑p∈O n,v n p)=1+a := BinarySlack.balance hn
  rw [bal,pow_add,pow_one] at dec
  change (3*(∏p∈T,2^v n p))*(3*(∏p∈H,2^v n p))≤16*k*(4*rad k) at total
  change 9*2^a≤32*k*rad k
  nlinarith only [total,dec]

theorem decomposition {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n=2^n.factorization 2*((2^n.factorization 2+1)*cof n) := by
  have eq:=Nat.prod_primeFactors_pow_factorization hn.2.ne'
  change n=∏p∈n.primeFactors,X n p at eq
  rw [←mul_prod_erase _ (X n) (two hn)] at eq
  change n=2^n.factorization 2*(∏p∈O n,X n p) at eq
  rwa [CofactorBalance.decomposition hn] at eq

theorem radical {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n≤20*(cof n)^3*(rad (cof n))^2 := by
  let k:=cof n
  let r:=rad k
  let b:=2^n.factorization 2
  have pos : 0<k*r := Nat.mul_pos (positive n) (prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  have up:=binary hn
  change 9*b≤32*k*r at up
  have bcap : b≤4*(k*r) := by nlinarith only [up,pos]
  have pc : b+1≤5*(k*r) := by omega
  have val:=decomposition hn
  change n=b*((b+1)*k) at val
  conv_lhs => rw [val]
  calc _≤(4*(k*r))*((5*(k*r))*k) := Nat.mul_le_mul bcap (Nat.mul_le_mul_right _ pc)
       _=_ := by dsimp only [r,k];ring
theorem fifth {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : n≤20*(cof n)^5 := by
  have cap:=Nat.le_of_dvd (positive n) (Nat.prod_primeFactors_dvd (cof n))
  apply (radical hn).trans
  calc _≤20*(cof n)^3*(cof n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
       _=_ := by ring

theorem largest {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P) (small : ∀ q∈(cof n).primeFactors,q≤P) :
    n≤20*2^(5*P^2) := by
  have cd:=CofactorSmooth.cofactor_dvd hn Pg small
  let e:=(P-1)/2
  have form : CofactorSmooth.budget P=(primorial P)^e := by simp only [CofactorSmooth.budget,primorial,e,Finset.prod_pow]
  rw [form] at cd
  have cap:=Nat.le_of_dvd (pow_pos (primorial_pos _) _) cd
  have step : (primorial P)^e≤2^(P^2) := by
    calc _≤(4^P)^e := Nat.pow_le_pow_left (primorial_le_four_pow P) e
         _=2^(P*(2*e)) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul];ring_nf
         _≤_ := Nat.pow_le_pow_right (by decide) (by rw [pow_two];apply Nat.mul_le_mul_left;dsimp [e];omega)
  apply (fifth hn).trans
  rw [Nat.mul_comm 5 (P^2),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cap.trans step) 5)

theorem near_cubic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (m : ℕ) :
    n^m≤2^(18*m*2^m)*(cof n)^(3*m+6) := by
  let a:=n.factorization 2
  let k:=cof n
  let L:=Nat.log 2 k
  have key : m*(1+a)≤(m+3)*L+9*m*2^m := CofactorEntropy.slope hn m
  have mass : 2^L≤k := Nat.pow_log_le_self 2 (positive n).ne'
  have f : 2^a+1≤2^(a+1) := by rw [pow_succ];have :=Nat.one_le_two_pow (n:=a);omega
  have eq:=decomposition hn
  change n=2^a*((2^a+1)*k) at eq
  have bound : n≤2^(2*(a+1))*k := by
    rw [eq]
    calc _≤2^a*(2^(a+1)*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)
         _=2^(a+(a+1))*k := by rw [pow_add (2:ℕ) a (a+1),Nat.mul_assoc]
         _≤_ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have e : 2*(a+1)*m≤18*m*2^m+L*(2*m+6) := by nlinarith only [key]
  calc
    n^m≤(2^(2*(a+1))*k)^m := Nat.pow_le_pow_left bound _
    _=2^(2*(a+1)*m)*k^m := by rw [mul_pow,pow_mul (2:ℕ) (2*(a+1)) m]
    _≤2^(18*m*2^m+L*(2*m+6))*k^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
    _≤2^(18*m*2^m)*(k^(2*m+6)*k^m) := by rw [pow_add (2:ℕ) (18*m*2^m) _,pow_mul (2:ℕ) L (2*m+6),Nat.mul_assoc];gcongr
    _=_ := by rw [←pow_add];congr 2 <;> omega
#print axioms binary
#print axioms fifth
#print axioms largest
#print axioms near_cubic
end UnitaryResearch.CofactorPolynomial
