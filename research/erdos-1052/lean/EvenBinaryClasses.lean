import EvenOrders
/-! Congruence classes for the two lowest even layers of a binary exponent. -/
namespace UnitaryResearch.EvenBinaryClasses
open Finset UnitaryResearch.EvenOrders
set_option maxHeartbeats 2000000

theorem order_power {p k : ℕ} [Fact p.Prime] (np : p≠2) (x : ZMod p) (e : x^(2^k) = -1) :
    2^(k+1)∣p-1 := by
  have neg : (-1:ZMod p)≠1 := by
    intro hp
    have h2 : (2:ZMod p)=0 := by linear_combination -hp
    exact np ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  have eq : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,e]; norm_num
  obtain ⟨j,jb,jv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one eq)
  have gt : k<j := by
    by_contra! le
    have dv : orderOf x∣2^k := jv ▸ pow_dvd_pow 2 le
    exact neg (e.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dv))
  have nz : x≠0 := by rintro rfl; simp at eq
  have h := ZMod.orderOf_dvd_card_sub_one nz
  rwa [jv,show j=k+1 by omega] at h

theorem base4 {m p : ℕ} (pr : p.Prime) (dv : p∣4^m+1) (mp : 0 < m) : p%4=1 := by
  letI : Fact p.Prime := ⟨pr⟩
  have np : p≠2 := by rintro rfl; have even : 2∣4^m := (show 2∣4 by decide).trans (dvd_pow_self 4 mp.ne'); omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have e : ((2:ZMod p)^m)^(2^1) = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num; linear_combination z
  have bound := order_power np _ e
  have := pr.two_le
  norm_num at bound
  omega

theorem base16 {m p : ℕ} (pr : p.Prime) (dv : p∣16^m+1) (mp : 0 < m) : p%16=1 := by
  letI : Fact p.Prime := ⟨pr⟩
  have np : p≠2 := by rintro rfl; have even : 2∣16^m := (show 2∣16 by decide).trans (dvd_pow_self 16 mp.ne'); omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have e : ((2:ZMod p)^m)^(2^2) = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num; linear_combination z
  have bound := order_power np _ e
  have lo := pr.two_le
  norm_num at bound
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff np).mpr (Or.inl (show p%8=1 by omega))
  have eq : ((y^m):ZMod p)^(2^3) = -1 := by
    calc
      _ = ((y*y)^m)^(2^2) := by ring
      _ = _ := hy ▸ e
  have full := order_power np _ eq
  norm_num at full
  omega

def residuePrimes (b m M r : ℕ) := (b^m+1).primeFactors.filter (fun p => p%M=r)
theorem four {m : ℕ} (od : Odd m) :
    let P:=residuePrimes 4 m 8 5
    2^m.primeFactors.card≤P.card+(P∩m.primeFactors).card := by
  have eq : witnesses 4 m=residuePrimes 4 m 8 5 := by
    ext p
    simp only [witnesses,residuePrimes,mem_filter]
    apply and_congr_right; intro pf
    have h := base4 (Nat.prime_of_mem_primeFactors pf) (Nat.dvd_of_mem_primeFactors pf) od.pos
    omega
  simpa only [←eq] using count (b:=4) (by decide) (by decide) od

theorem sixteen {m : ℕ} (od : Odd m) :
    let P:=residuePrimes 16 m 32 17
    2^m.primeFactors.card≤P.card+(P∩m.primeFactors).card := by
  have eq : witnesses 16 m=residuePrimes 16 m 32 17 := by
    ext p
    simp only [witnesses,residuePrimes,mem_filter]
    apply and_congr_right; intro pf
    have h := base16 (Nat.prime_of_mem_primeFactors pf) (Nat.dvd_of_mem_primeFactors pf) od.pos
    omega
  simpa only [←eq] using count (b:=16) (by decide) (by decide) od
#print axioms four
#print axioms sixteen
end UnitaryResearch.EvenBinaryClasses
