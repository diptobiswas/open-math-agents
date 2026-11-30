import MersenneCore
/-! An odd prime power one below a power of two must have exponent one. -/
namespace UnitaryResearch.PureExponent
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 1900000

theorem simple {p e t : ℕ} (pr : p.Prime) (pn : p≠2) (ep : 0<e) (eq : p^e+1=2^t) : e=1 := by
  have op:=pr.odd_of_ne_two pn
  have pbig : 3≤p := by have := pr.two_le;omega
  have pe : p≤p^e := Nat.le_self_pow ep.ne' p
  have tb : 2≤t := by by_contra! low;interval_cases t <;> norm_num at eq <;> omega
  have four : 4∣p^e+1 := eq ▸ pow_dvd_pow 2 tb
  have oe : Odd e := by
    rcases Nat.even_or_odd e with ⟨j,he⟩|od
    · obtain ⟨w,ww⟩:=op.pow (n:=j)
      rw [he,pow_add,ww] at four
      have eq : (2*w+1)*(2*w+1)+1=4*(w*w+w)+2 := by ring
      rw [eq] at four
      omega
    · exact od
  have div : p+1∣2^t := eq ▸ (by simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow p 1)
  obtain ⟨j,le,pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have same : j=t := by
    by_contra ne
    have step : j+1≤t := by omega
    have zero : 2*(p+1)∣p^e+1 := by rw [eq,pow,←pow_succ'];exact pow_dvd_pow 2 step
    let m:=2*(p+1)
    have z : (m:ZMod m)=0 := ZMod.natCast_self _
    have sq : (p:ZMod m)^2=1 := by
      obtain ⟨v,hv⟩:=op
      have exact : p^2=1+m*v := by dsimp [m];rw [hv];ring
      have cast := congrArg (fun x : ℕ => (x:ZMod m)) exact
      push_cast at cast
      rwa [z,zero_mul,add_zero] at cast
    have minus := (ZMod.natCast_eq_zero_iff _ _).mpr zero
    change ((p^e+1:ℕ):ZMod m)=0 at minus
    push_cast at minus
    obtain ⟨w,ew⟩:=oe
    rw [ew,pow_succ,pow_mul,sq,one_pow,one_mul] at minus
    have hit : m∣p+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact minus)
    have bound:=Nat.le_of_dvd (Nat.succ_pos p) hit
    dsimp [m] at bound
    omega
  rw [same,←eq] at pow
  exact Nat.pow_right_injective pr.two_le (by simpa only [pow_one] using (Nat.add_right_cancel pow).symm)
theorem of_mem {n p : ℕ} (hp : p∈CofactorBalance.pure n) : n.factorization p=1 := by
  have base:=(mem_sdiff.mp hp).1
  have pos:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase base)
  exact simple (Nat.prime_of_mem_primeFactors (mem_of_mem_erase base)) (ne_of_mem_erase base) (by omega)
    ((Nat.add_comm _ _).trans (MersenneCore.pure_form hp))
#print axioms of_mem
end UnitaryResearch.PureExponent
