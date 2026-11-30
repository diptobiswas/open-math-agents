import CofactorQuadratic
import OddPowerQuotient
/-! Any odd shift containing eight is at a prime in the cofactor.
Its entire binary valuation comes from p+1. -/
namespace UnitaryResearch.CofactorTwoAdic
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 1700000
def v (n p : ℕ) := (1+X n p).factorization 2
def high (n : ℕ) := (O n).filter (fun p => 3≤v n p)
def low (n : ℕ) := (O n) \ high n
theorem never {p a : ℕ} (pp : p.Prime) (pn : p≠2) (res : p%8=7) : ¬p∣2^a+1 := by
  letI : Fact p.Prime := ⟨pp⟩
  intro dv
  have hh:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at hh
  have eq : (2:ZMod p)^a= -1 := by linear_combination hh
  have sq:=(ZMod.exists_sq_eq_two_iff pn).mpr (Or.inr res)
  have neg : IsSquare (-1:ZMod p) := eq ▸ sq.pow a
  exact (ZMod.exists_sq_eq_neg_one_iff.mp neg) (by omega)
theorem residue {n p : ℕ} (hp : p∈high n) : p%8=7 ∧ Odd (n.factorization p) := by
  obtain ⟨base,hi⟩:=mem_filter.mp hp
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase base)
  have odd:=pp.odd_of_ne_two (ne_of_mem_erase base)
  have dv : 8∣1+X n p := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hi
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  change ((1+X n p:ℕ):ZMod 8)=0 at z
  simp only [X,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at z
  have neg : (p:ZMod 8)^n.factorization p= -1 := by linear_combination z
  have sq : (p:ZMod 8)^2=1 := by
    rw [←ZMod.natCast_mod p 8]
    have mod:=Nat.mod_lt p (by decide : 0<8)
    have parity : p%8%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2∣8),Nat.odd_iff.mp odd]
    generalize eq : p%8=r at mod parity ⊢
    interval_cases r <;> first | decide +kernel | omega
  rcases Nat.even_or_odd (n.factorization p) with ⟨j,hj⟩|od
  · rw [hj,←Nat.two_mul,pow_mul,sq,one_pow] at neg
    exact ((by decide : (1:ZMod 8)≠ -1) neg).elim
  · obtain ⟨j,hj⟩:=od
    rw [hj,pow_add,pow_one,pow_mul,sq,one_pow,one_mul] at neg
    exact ⟨by simpa only [ZMod.val_natCast,show (-1:ZMod 8).val=7 by decide] using congrArg ZMod.val neg,⟨j,hj⟩⟩
theorem base {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈high n) : p∈(cof n).primeFactors := by
  have b:=(mem_filter.mp hp).1
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase b)
  have pos:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase b)
  have d : p∣∏q∈O n,X n q := (dvd_pow_self p (by omega : n.factorization p≠0)).trans (dvd_prod_of_mem (X n) b)
  rw [decomposition hn] at d
  exact Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_mul.mp d).resolve_left (never pp (ne_of_mem_erase b) (residue hp).1),(positive n).ne'⟩
theorem cost {n p : ℕ} (hp : p∈high n) : 2^v n p≤p+1 := by
  have b:=(mem_filter.mp hp).1
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase b)
  have od:=(residue hp).2
  obtain ⟨j,hj⟩ : p+1∣p^n.factorization p+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow p 1
  have oj:=OddPowerQuotient.odd (pp.odd_of_ne_two (ne_of_mem_erase b)) od hj
  have pow:=Nat.ordProj_dvd (1+X n p) 2
  change 2^v n p∣1+p^n.factorization p at pow
  rw [Nat.add_comm 1,hj] at pow
  have cop : (2^v n p).Coprime j := (Nat.coprime_two_left.mpr oj).pow_left _
  exact Nat.le_of_dvd (Nat.succ_pos p) (cop.dvd_of_dvd_mul_right pow)
#print axioms base
#print axioms cost
end UnitaryResearch.CofactorTwoAdic
