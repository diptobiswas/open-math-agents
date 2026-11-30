import EvenBinaryClasses
import Aurifeuillean
/-! On multiplying an odd index by 5 or 7 modulo 8 the two Aurifeuillean
factors inherit old factors in a specific order. -/
namespace UnitaryResearch.AurifBlocks
open Nat
set_option maxHeartbeats 2200000
def x (u : ℕ) := 2^u
def y (u : ℕ) := 2^((u+1)/2)
def low (u : ℕ) := x u+1-y u
def high (u : ℕ) := x u+1+y u
theorem y_le {u : ℕ} (od : Odd u) : y u≤x u := Nat.pow_le_pow_right (by decide) (by have := od.pos; omega)
theorem low_add {u : ℕ} (od : Odd u) : low u+y u=x u+1 := by have := y_le od; unfold low; omega
theorem block_pos {u : ℕ} (od : Odd u) : 0<low u ∧ 0<high u := by have := y_le od; unfold low high; omega
theorem ysq {u : ℕ} (od : Odd u) : y u^2=2*x u := by
  unfold x y
  rw [←pow_mul,←pow_succ']
  congr 1
  obtain ⟨k,h⟩ := od
  omega
theorem pair {u : ℕ} (od : Odd u) : low u*high u=4^u+1 := by
  have sq : x u^2=4^u := by unfold x; rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
  have h := low_add od
  unfold high
  nlinarith only [ysq od,sq,congrArg (fun z : ℕ => z*(x u+1+y u)) h]
theorem two_y {u : ℕ} (od : Odd u) : 2∣y u := dvd_pow_self 2 (by have := od.pos; omega)
theorem cop {u : ℕ} (od : Odd u) : (low u).Coprime (high u) := by
  apply Nat.coprime_of_dvd
  intro p pr pl ph
  have l:=low_add od
  have diff : high u=low u+2*y u := by unfold high; omega
  have dv := (Nat.dvd_add_right pl).mp (diff ▸ ph)
  have two : p∣2 := (pr.dvd_mul.mp dv).elim id pr.dvd_of_dvd_pow
  have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp two
  subst p
  have even : 2∣x u := dvd_pow_self 2 od.pos.ne'
  have ey := two_y od
  omega

theorem castlow {m u : ℕ} (od : Odd u) : (low u:ZMod m)=(x u:ZMod m)+1-(y u:ZMod m) := by
  have h := congrArg (fun z : ℕ => (z:ZMod m)) (low_add od)
  push_cast at h
  linear_combination h
theorem casthigh (m u : ℕ) : (high u:ZMod m)=(x u:ZMod m)+1+(y u:ZMod m) := by unfold high; push_cast; rfl
theorem xmul (u r : ℕ) : x (u*r)=x u^r := by unfold x; rw [pow_mul]
theorem ymul {u r : ℕ} (ou : Odd u) (orr : Odd r) : y (u*r)=y u*x u^(r/2) := by
  unfold x y
  rw [←pow_mul,←pow_add]
  congr 1
  obtain ⟨a,ha⟩ := ou
  obtain ⟨b,hb⟩ := orr
  rw [ha,hb]
  have z : (2*a+1)*(2*b+1)+1=2*((a+1)+(2*a+1)*b) := by ring
  rw [z,show (2*a+1+1)/2=a+1 by omega,show (2*b+1)/2=b by omega]
  omega

theorem inheritance {u r : ℕ} (ou : Odd u) (res : r%8=5 ∨ r%8=7) :
    (r%8=5 → high u∣low (u*r) ∧ low u∣high (u*r)) ∧
    (r%8=7 → low u∣low (u*r) ∧ high u∣high (u*r)) := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  have both := ou.mul ro
  have phase {m : ℕ} (fm : m∣4^u+1) :
      ((x u:ZMod m)^2=-1) ∧ ((x u:ZMod m)^4=1) := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr fm
    have ee : x u^2=4^u := by unfold x; rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
    rw [←ee] at z
    push_cast at z
    have neg : (x u:ZMod m)^2=-1 := by linear_combination z
    exact ⟨neg,by rw [show (4:ℕ)=2*2 by decide,pow_mul,neg];norm_num⟩
  have main {m : ℕ} (fm : m∣4^u+1) :
      (r%8=5 → (x (u*r):ZMod m)=x u ∧ (y (u*r):ZMod m)= -(y u:ZMod m)) ∧
      (r%8=7 → (x (u*r):ZMod m)= -(x u:ZMod m) ∧ (y (u*r):ZMod m)= -(y u:ZMod m)*(x u:ZMod m)) := by
    obtain ⟨sq,four⟩ := phase fm
    have eight : (x u:ZMod m)^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,four,one_pow]
    rw [xmul,ymul ou ro]
    push_cast
    constructor
    · intro rem
      rw [show r/2=4*(r/8)+2 by omega,show r=8*(r/8)+5 by omega]
      simp only [pow_add,pow_mul,eight,four,one_pow,one_mul]
      rw [show (5:ℕ)=4+1 by decide,pow_add,four,pow_one,one_mul,sq];ring_nf;trivial
    · intro rem
      rw [show r/2=4*(r/8)+3 by omega,show r=8*(r/8)+7 by omega]
      simp only [pow_add,pow_mul,eight,four,one_pow,one_mul]
      rw [show (7:ℕ)=4+3 by decide,pow_add,four,one_mul,pow_succ _ 2,sq];ring_nf;trivial
  have ldiv : low u∣4^u+1 := pair ou ▸ dvd_mul_right _ _
  have hdiv : high u∣4^u+1 := pair ou ▸ dvd_mul_left _ _
  have lz : (x u:ZMod (low u))+1-(y u:ZMod (low u))=0 := (castlow ou).symm.trans (ZMod.natCast_eq_zero_iff _ _ |>.mpr (dvd_refl _))
  have hz : (x u:ZMod (high u))+1+(y u:ZMod (high u))=0 := (casthigh ..).symm.trans (ZMod.natCast_eq_zero_iff _ _ |>.mpr (dvd_refl _))
  constructor
  · intro rem
    obtain ⟨x1,y1⟩:=(main hdiv).1 rem
    obtain ⟨x2,y2⟩:=(main ldiv).1 rem
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [castlow both,x1,y1];linear_combination hz
    · apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [casthigh,x2,y2];linear_combination lz
  · intro rem
    obtain ⟨x1,y1⟩:=(main ldiv).2 rem
    obtain ⟨x2,y2⟩:=(main hdiv).2 rem
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [castlow both,x1,y1];linear_combination -(x u:ZMod (low u))*lz+(phase ldiv).1
    · apply (ZMod.natCast_eq_zero_iff _ _).mp; rw [casthigh,x2,y2];linear_combination -(x u:ZMod (high u))*hz+(phase hdiv).1

#print axioms inheritance
end UnitaryResearch.AurifBlocks
