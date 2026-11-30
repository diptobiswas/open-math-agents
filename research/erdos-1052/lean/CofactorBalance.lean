import BinarySlack
/-! The odd part of n is (2^a+1) times the product of all odd parts of
the shifted odd components. -/
namespace UnitaryResearch.CofactorBalance
open Finset Nat UnitaryResearch.ComponentModel
set_option maxHeartbeats 2000000
def oddShift (n p : ℕ) := ordCompl[2] (1+X n p)
def cof (n : ℕ) := ∏ p∈O n,oddShift n p
def mixed (n : ℕ) := (O n).filter (fun p => oddShift n p≠1)
def pure (n : ℕ) := O n \ mixed n

theorem shift_pos (n p : ℕ) : 0<oddShift n p := by
  have h:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change _*oddShift n p=1+X n p at h
  by_contra! bad
  rw [show oddShift n p=0 by omega,mul_zero] at h
  omega
theorem odd_shift (n p : ℕ) : ¬2∣oddShift n p := Nat.not_dvd_ordCompl Nat.prime_two (by positivity)
theorem positive (n : ℕ) : 0<cof n := prod_pos (fun p _ => shift_pos n p)
theorem decomposition {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p∈O n,X n p)=(2^n.factorization 2+1)*cof n := by
  have e := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  change (∏ p∈n.primeFactors,X n p)=n at e
  rw [←mul_prod_erase n.primeFactors (X n) (two hn)] at e
  change X n 2*(∏ p∈O n,X n p)=n at e
  have s:=UnitaryResearch.unitary_product hn
  change (∏ p∈n.primeFactors,(1+X n p))=2*n at s
  rw [←mul_prod_erase n.primeFactors (fun p => 1+X n p) (two hn)] at s
  change (1+X n 2)*(∏ p∈O n,(1+X n p))=2*n at s
  have parts : (∏ p∈O n,(1+X n p))=2^(1+n.factorization 2)*cof n := by
    calc
      _=∏ p∈O n,(2^((1+X n p).factorization 2)*oddShift n p) :=
        prod_congr rfl (fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2).symm)
      _=_ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum,BinarySlack.balance hn];rfl
  rw [parts] at s
  replace s:=s.trans (congrArg (fun z : ℕ => 2*z) e.symm)
  unfold X at s
  rw [pow_add,pow_one] at s
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2*2^n.factorization 2) (by simpa only [X,add_comm 1, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using s.symm)
theorem mixed_product (n : ℕ) : (∏ p∈mixed n,oddShift n p)=cof n := by
  exact prod_filter_of_ne (fun p _ h => h)
theorem size (n : ℕ) : 3^(mixed n).card≤cof n := by
  rw [←mixed_product,←prod_const]
  apply prod_le_prod'
  intro p hp
  have val := (mem_filter.mp hp).2
  have pos:=shift_pos n p
  have odd:=odd_shift n p
  omega
#print axioms decomposition
#print axioms size
end UnitaryResearch.CofactorBalance
