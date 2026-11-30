import PrimitiveParity
import OddSingleton
/-! An ascending obstruction from prime powers dividing the odd binary exponent.
A primitive prime either lies again in that exponent or is shared in the number. -/
namespace UnitaryResearch.BinarySharedLayers
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
set_option maxHeartbeats 1400000

theorem alternative {n a r j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a)
    (od : Odd a) (out : 3∉shared n) (pr : r.Prime) (r3 : r%3=2) (jpos : 0<j)
    (dvd : r^j∣a) : ∃ p : ℕ,p.Prime ∧ p%3=2 ∧ 2*r^j<p ∧ p∣2^a+1 ∧
    orderOf (-(2:ZMod p))=r^j ∧ (p∣a ∨ p∈shared n) := by
  obtain ⟨u,ue⟩ := dvd
  have ud : u∣a := ue ▸ dvd_mul_left u _
  have rd : r∣a := (dvd_pow_self r jpos.ne').trans (ue ▸ dvd_mul_right _ _)
  have rn : r≠2 := fun e => od.not_two_dvd_nat (e ▸ rd)
  have ro := pr.odd_of_ne_two rn
  have rbig : 5≤r := by have := pr.two_le; omega
  have uo : Odd u := (Nat.odd_mul.mp (ue ▸ od)).2
  obtain ⟨p,pp,big,pm,pd,po,ord⟩ := PrimitiveParity.primitive_layer pr ro rbig r3 jpos
  have p2 : p≠2 := by omega
  letI : Fact p.Prime := ⟨pp⟩
  have nz : -(2:ZMod p)≠0 := neg_ne_zero.mpr (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)))
  have odr := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at odr
  have ev : 2∣p-1 := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two p2; omega
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (ro.pow (n:=j)).not_two_dvd_nat
  have ge := Nat.le_of_dvd (show 0<p-1 by omega) (cop.mul_dvd_of_dvd_of_dvd ev odr)
  have whole := BinaryLayers.seed_lift od (show r^j∣a from ⟨u,ue⟩) pd
  refine ⟨p,pp,pm,by omega,whole,ord,?_⟩
  by_cases pa : p∣a
  · exact Or.inl pa
  right
  have vu : u.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (fun pu => pa (pu.trans ud))
  have val := ConflictProgressions.lift pp p2 pd uo
  rw [←ue,vu,add_zero] at val
  have bd : 3∣2^a+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1
  exact (ConflictPairs.edge hn ea pp p2 Nat.prime_three (by decide) whole bd (by omega) (val ▸ po)).resolve_right out

theorem last_layer {n a r j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a)
    (od : Odd a) (out : 3∉shared n) (pr : r.Prime) (r3 : r%3=2) (jpos : 0<j) (dvd : r^j∣a)
    (last : ∀ p∈a.primeFactors,p%3=2 → p≤r) :
    ∃ p∈shared n,p%3=2 ∧ 2*r^j<p ∧ p∣2^a+1 ∧ orderOf (-(2:ZMod p))=r^j := by
  obtain ⟨p,pp,pm,le,pd,ord,h⟩ := alternative hn ea od out pr r3 jpos dvd
  have ge := Nat.le_self_pow jpos.ne' r
  have bad : ¬p∣a := fun d => by have := last p (Nat.mem_primeFactors.mpr ⟨pp,d,od.pos.ne'⟩) pm; omega
  exact ⟨p,h.resolve_left bad,pm,le,pd,ord⟩

theorem five_factors {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a)
    (od : Odd a) (only : shared n={5}) {r : ℕ} (rf : r∈a.primeFactors) : r%3≠2 := by
  intro rm
  let R := a.primeFactors.filter (fun p => p%3=2)
  have live : R.Nonempty := ⟨r,mem_filter.mpr ⟨rf,rm⟩⟩
  let t := R.max' live
  have ht : t∈R := max'_mem ..
  obtain ⟨tf,tm⟩ := mem_filter.mp ht
  have p := Nat.prime_of_mem_primeFactors tf
  have t2 : t≠2 := fun e => od.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors tf)
  have high : 5≤t := by have := p.two_le; omega
  have out : 3∉shared n := by simp [only]
  obtain ⟨q,hit,_,big,_,_⟩ := last_layer (j:=1) hn ea od out p tm (by decide)
    (by simpa using Nat.dvd_of_mem_primeFactors tf)
    (fun u uf um => le_max' _ u (mem_filter.mpr ⟨uf,um⟩))
  have eq : q=5 := mem_singleton.mp (only ▸ hit)
  simp [eq] at big
  omega

#print axioms alternative
#print axioms last_layer
#print axioms five_factors
end UnitaryResearch.BinarySharedLayers
