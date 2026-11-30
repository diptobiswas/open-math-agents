import CofactorSmooth
/-! A component x with x+1=2^i d and x dividing k(2^a+1)
divides two smaller combinations, from the remainders on either side
of the nearest multiple of i. -/
namespace UnitaryResearch.CofactorRemainder
open Nat
set_option maxHeartbeats 1700000
theorem congruences {x a i d k : ℕ} (ip : 0 < i) (shift : 2^i*d=x+1) (whole : x∣k*(2^a+1)) :
    x∣k*(2^(a%i)+d^(a/i)) ∧ x∣k*(1+2^(i-a%i)*d^(a/i+1)) := by
  let u:=a/i
  let r:=a%i
  have dec : i*u+r=a := Nat.div_add_mod a i
  have rc : r≤ i := (Nat.mod_lt a ip).le
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr whole
  push_cast at z
  have one : (2:ZMod x)^i*(d:ZMod x)=1 := by
    have h:=congrArg (fun t : ℕ => (t:ZMod x)) shift
    push_cast at h
    simpa using h
  have old : (2:ZMod x)^a*(d:ZMod x)^u=(2:ZMod x)^r := by
    calc _=(2:ZMod x)^r*((2^i)*(d:ZMod x))^u := by rw [←dec,pow_add,pow_mul,mul_pow];ring
         _=_ := by rw [one,one_pow,mul_one]
  have zz : (k:ZMod x)*((2:ZMod x)^r+(d:ZMod x)^u)=0 := by
    rw [←old];linear_combination (d:ZMod x)^u*z
  have neg : (2:ZMod x)^r*((2:ZMod x)^(i-r)*(d:ZMod x))=1 := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le rc,one]
  have yy : (k:ZMod x)*(1+(2:ZMod x)^(i-r)*(d:ZMod x)^(u+1))=0 := by
    rw [←neg,pow_succ]
    linear_combination ((2:ZMod x)^(i-r)*(d:ZMod x))*zz
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp;push_cast;exact zz
  · apply (ZMod.natCast_eq_zero_iff _ _).mp;push_cast;exact yy

theorem half {x a i d k : ℕ} (xp : 0<x) (ip : 0 < i) (dp : 0<d) (kp : 0<k)
    (shift : 2^i*d=x+1) (whole : x∣k*(2^a+1)) :
    2^i≤4*k*(2^(i/2)*d^(a/i+1)) := by
  let M:=2^(i/2)*d^(a/i+1)
  have mp : 0 < M := Nat.mul_pos (by positivity) (pow_pos dp _)
  have up : 2^i≤2*x := by have h:=Nat.le_mul_of_pos_right (2^i) dp;omega
  have ⟨first,second⟩:=congruences ip shift whole
  have dlim : d^(a/i)≤M := (Nat.pow_le_pow_right dp (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have bound : x≤k*(2*M) := by
    by_cases low : a%i≤ i/2
    · have rl : 2^(a%i)≤M := (Nat.pow_le_pow_right (by decide) low).trans (Nat.le_mul_of_pos_right _ (pow_pos dp _))
      exact (Nat.le_of_dvd (Nat.mul_pos kp (by positivity)) first).trans (Nat.mul_le_mul_left k (by omega))
    · have rl : i-a%i≤ i/2 := by omega
      have pl : 2^(i-a%i)*d^(a/i+1)≤M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) rl)
      exact (Nat.le_of_dvd (Nat.mul_pos kp (by positivity)) second).trans (Nat.mul_le_mul_left k (by omega))
  change 2^i≤4*k*M
  nlinarith only [up,bound]

def bitBudget (d : ℕ) := Nat.log 2 d+1
theorem bitBound (d : ℕ) : d≤2^bitBudget d := (Nat.lt_pow_succ_log_self (by decide) d).le
theorem exponent {x a i d k t : ℕ} (xp : 0<x) (ip : 0 < i) (dp : 0<d) (kp : 0<k)
    (tp : 0<t) (shift : 2^i*d=x+1) (whole : x∣k*(2^a+1)) :
    i≤a/(2*t)+2*(2+bitBudget k+(2*t+1)*bitBudget d) := by
  by_cases low : i≤a/(2*t)
  · omega
  · have quotient : a/i≤2*t := by
      by_contra! high
      have hh:=(Nat.le_div_iff_mul_le ip).mp high.le
      have rev:=(Nat.le_div_iff_mul_le (by omega : 0<2*t)).mpr (show i*(2*t)≤a by simpa only [Nat.mul_comm] using hh)
      omega
    have base:=half xp ip dp kp shift whole
    have bound : 4*k*(2^(i/2)*d^(a/i+1))≤2^(2+bitBudget k+(i/2)+(2*t+1)*bitBudget d) := by
      have pw := (Nat.pow_le_pow_left (bitBound d) (a/i+1)).trans (Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ quotient))
      calc _≤4*2^bitBudget k*(2^(i/2)*(2^bitBudget d)^(2*t+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (bitBound k)) (Nat.mul_le_mul_left _ pw)
           _=_ := by rw [show 2+bitBudget k+(i/2)+(2*t+1)*bitBudget d=2+bitBudget k+(i/2)+(bitBudget d)*(2*t+1) by ring,pow_add (2:ℕ) (2+bitBudget k+i/2),pow_add (2:ℕ) (2+bitBudget k),pow_add (2:ℕ) 2,pow_mul];ring
    have step:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (base.trans bound)
    have cancel (v B : ℕ) (h : v≤v/2+B) : v≤2*B := by omega
    apply (cancel i (2+bitBudget k+(2*t+1)*bitBudget d) _).trans (Nat.le_add_left _ _)
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using step
#print axioms half
#print axioms exponent
end UnitaryResearch.CofactorRemainder
