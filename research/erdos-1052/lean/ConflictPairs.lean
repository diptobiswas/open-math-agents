import UnitaryClosure
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-! A divisibility edge between two prime factors of the binary numerator
forces at least one endpoint to have two suppliers. Disjoint edges force
distinct shared primes. -/
namespace UnitaryResearch.ConflictPairs
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.UnitaryClosure
set_option maxHeartbeats 2500000

theorem shared_of_pair {n p u r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hu : u∈n.primeFactors) (ne : p≠u) (pr : r.Prime) (n2 : r≠2)
    (d : r∣1+X n p) (f : r∣1+X n u) : r∈shared n := by
  have hit := (pr.dvd_mul.mp (d.trans (SieveConstraints.shifted_component_dvd hn hp))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pr,hit,hn.2.ne'⟩⟩,
    Finset.one_lt_card.mpr ⟨p,mem_filter.mpr ⟨hp,d⟩,u,mem_filter.mpr ⟨hu,f⟩,ne⟩⟩

theorem edge {n p r a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a)
    (pp : p.Prime) (pn : p≠2) (rp : r.Prime) (rn : r≠2) (pd : p∣2^a+1) (rd : r∣2^a+1)
    (step : r∣p+1) (odd : Odd ((2^a+1).factorization p)) : p∈shared n ∨ r∈shared n := by
  by_cases present : p∈shared n
  · exact Or.inl present
  right
  have eq : 1+X n 2=2^a+1 := by simp [X,ha,add_comm]
  have pos := (pp.dvd_mul.mp ((eq ▸ pd).trans (SieveConstraints.shifted_component_dvd hn (two hn)))).resolve_left
    (fun d => pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  have pf := Nat.mem_primeFactors.mpr ⟨pp,pos,hn.2.ne'⟩
  have val := local_fact hn (two hn) pp pn (eq ▸ pd) present
  rw [eq] at val
  have oe : Odd (n.factorization p) := val ▸ odd
  have div : r∣p^n.factorization p+1 := step.trans (by simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow p 1)
  exact shared_of_pair hn pf (two hn) pn rp rn (by simpa only [X,add_comm] using div) (eq ▸ rd)

theorem pair_above (N : ℕ) :
    ∃ r p : ℕ,N<r ∧ r<p ∧ r.Prime ∧ p.Prime ∧ r%8=3 ∧ p%8=3 ∧ r∣p+1 := by
  obtain ⟨r,gt,rp,rm⟩ := Nat.forall_exists_prime_gt_and_modEq N (q:=8) (a:=3) (by decide) (by decide)
  have res : r%8=3 := rm
  have cop : (4*r-1).Coprime (8*r) := by
    apply Nat.coprime_of_dvd
    intro j jp d1 d2
    rcases jp.dvd_mul.mp d2 with eight|rr
    · have two := (Nat.dvd_prime_pow Nat.prime_two).mp (show j∣2^3 from eight)
      obtain ⟨k,_,eq⟩ := two
      have jk : j=2 := by
        have h := jp.dvd_of_dvd_pow (show j∣2^k by rw [←eq])
        exact (Nat.prime_dvd_prime_iff_eq jp Nat.prime_two).mp h
      rw [jk] at d1
      have := rp.pos
      omega
    · have eq : j=r := (Nat.prime_dvd_prime_iff_eq jp rp).mp rr
      subst j
      have d3 : r∣4*r := dvd_mul_left r 4
      have d4 := Nat.dvd_sub d3 d1
      have one : 4*r-(4*r-1)=1 := by have := rp.pos; omega
      exact rp.not_dvd_one (one ▸ d4)
  obtain ⟨p,high,pp,pm⟩ := Nat.forall_exists_prime_gt_and_modEq r (q:=8*r) (a:=4*r-1) (by have := rp.pos; omega) cop
  have p8 := pm.of_dvd (show 8∣8*r from dvd_mul_right _ _)
  have pr := pm.of_dvd (show r∣8*r from dvd_mul_left _ _)
  change p%8=(4*r-1)%8 at p8
  have odd : r%2=1 := by omega
  have sum := pr.add_right 1
  have add : 4*r-1+1=4*r := by have := rp.pos; omega
  rw [add] at sum
  have dv : r∣p+1 := Nat.modEq_zero_iff_dvd.mp (sum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r 4)))
  exact ⟨r,p,gt,high,rp,pp,res,by omega,dv⟩

theorem minus_two {p : ℕ} (pr : p.Prime) (res : p%8=3) : Odd (p/2) ∧ p∣2^(p/2)+1 := by
  haveI : Fact p.Prime := ⟨pr⟩
  have n2 : p≠2 := by omega
  have pp : p%2=1 := by omega
  have sym : legendreSym p 2 = -1 := by rw [legendreSym.at_two n2,ZMod.χ₈_nat_eq_if_mod_eight]; simp [res,pp]
  have pow := legendreSym.eq_pow (p:=p) (2:ℤ)
  rw [sym] at pow
  norm_num at pow
  refine ⟨Nat.odd_iff.mpr (by omega),?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [←pow]
  ring

#print axioms edge
#print axioms pair_above
#print axioms minus_two
end UnitaryResearch.ConflictPairs
