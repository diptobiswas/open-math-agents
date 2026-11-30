import SemiprimeFinitePrices
import Mathlib.NumberTheory.Fermat
/-! A prime shifted half preserves every old odd valuation of p-1.
Each strict growth step introduces a new distinct odd prime. -/
namespace UnitaryResearch.SemiprimeUnitaryGrowth
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeGoodFibers
set_option maxHeartbeats 1600000

theorem exponent {p e q : ℕ} (big : 2 < p) (odd : Odd p) (ep : 0 < e)
    (pr : q.Prime) (eq : 1+p^e=2*q) : ∃j,e=2^j :=by
  obtain ⟨j,m,mo,em⟩:=Nat.exists_eq_two_pow_mul_odd ep.ne'
  let a:=p^(2^j)
  have ap : 2 < a :=big.trans_le (Nat.le_self_pow (by positivity : 2^j≠0) p)
  obtain ⟨s,as⟩:=(show Odd a from odd.pow)
  change a=2*s+1 at as
  have de : a+1∣a^m+1 :=by simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow a 1
  have row : 1+a^m=2*q :=by simpa only [em,pow_mul,a] using eq
  have div : s+1∣q :=by
    have raw : 2*(s+1)∣2*q :=by convert de using 1 <;> omega
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp raw
  have qm : s+1=q :=((pr.dvd_iff_eq (by omega : s+1≠1)).mp div).symm
  have same : a^m=a :=by omega
  have one :=(Nat.pow_eq_self_iff (by omega : 1<a)).mp same
  exact ⟨j,by simpa [one] using em⟩

theorem adjacent {a : ℕ} (ap : 1 < a) : (ordCompl[2] (a-1)).Coprime (ordCompl[2] (a+1)) :=by
  apply Nat.coprime_of_dvd
  intro p pp dl dr
  have l:=dl.trans (Nat.ordCompl_dvd (a-1) 2)
  have r:=dr.trans (Nat.ordCompl_dvd (a+1) 2)
  have d : p∣2 :=by simpa only [show a+1-(a-1)=2 by omega] using Nat.dvd_sub r l
  have e:=(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : a-1≠0) (e ▸ dl)

theorem power {p : ℕ} (pg : 1 < p) (j : ℕ) :
    ∃s,ordCompl[2] (p^(2^j)-1)=core p*s ∧ (core p).Coprime s :=by
  induction j with
  | zero => exact ⟨1,by simp [core],Nat.coprime_one_right _⟩
  | succ j ih =>
    obtain ⟨s,eq,cp⟩:=ih
    let a:=p^(2^j)
    have ap : 1<a :=Nat.one_lt_pow (by positivity) pg
    have twice : p^(2^(j+1))-1=(a-1)*(a+1) :=by
      rw [pow_succ,pow_mul];change a^2-1=_
      have t : a-1+1=a :=by omega
      nlinarith only [congrArg (fun z : ℕ => z*(a+1)) t,show a^2-1+1=a^2 by have :=Nat.one_le_pow 2 a (by omega);omega]
    rw [twice,Nat.ordCompl_mul]
    change ordCompl[2] (a-1)=core p*s at eq
    rw [eq]
    refine ⟨s*ordCompl[2] (a+1),Nat.mul_assoc ..,Nat.coprime_mul_iff_right.mpr ⟨cp,?_⟩⟩
    exact (adjacent ap).coprime_dvd_left (eq ▸ dvd_mul_right ..)

theorem unitary {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈good n) :
    ∃s, core (Half n p)=core p*s ∧ (core p).Coprime s :=by
  obtain ⟨op,_,pr,_,_⟩:=source hn hp
  have po:=(mem_sdiff.mp op).1
  have pf:=mem_of_mem_erase po
  have pp:=Nat.prime_of_mem_primeFactors pf
  have two:=ne_of_mem_erase po
  have pg:=pp.two_le
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
  have row:=(routing po).2
  change 1+p^n.factorization p=2*Half n p at row
  obtain ⟨j,ej⟩:=exponent (by omega) (pp.odd_of_ne_two two) ep pr row
  rw [ej] at row
  have eq : p^(2^j)-1=2*(Half n p-1) :=by have :=pr.two_le;omega
  have h:=power (by omega : 1<p) j
  rw [eq,show ordCompl[2] (2*(Half n p-1))=core (Half n p) from Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two] at h
  exact h

def rank (p : ℕ) :=(core p).primeFactors.card

theorem rank_step {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈good n)
    (strict : core p≠core (Half n p)) : rank p < rank (Half n p) :=by
  obtain ⟨s,eq,co⟩:=unitary hn hp
  obtain ⟨op,_,pr,_,_⟩:=source hn hp
  have pp:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp op).1)).two_le
  have ap : 0<core p :=Nat.ordCompl_pos 2 (by omega)
  have qp : 0<core (Half n p) :=Nat.ordCompl_pos 2 (by have :=pr.two_le;omega)
  have sp : s≠0 :=by intro z;simp [z] at eq;omega
  have sg : 1<s :=by
    by_contra! low
    have one : s=1 :=by omega
    exact strict (by simpa [one] using eq.symm)
  let r:=s.minFac
  have rp : r.Prime :=Nat.minFac_prime (by omega)
  have rs : r∣s :=Nat.minFac_dvd _
  have missing : r∉(core p).primeFactors :=fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,rp,Nat.dvd_of_mem_primeFactors h,rs⟩) co
  unfold rank
  rw [eq,Nat.primeFactors_mul ap.ne' sp]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨subset_union_left,fun same => missing (same ▸ mem_union_right _ (Nat.mem_primeFactors.mpr ⟨rp,rs,sp⟩))⟩

#print axioms exponent
#print axioms rank_step
end UnitaryResearch.SemiprimeUnitaryGrowth
