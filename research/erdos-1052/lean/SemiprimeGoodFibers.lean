import SemiprimePrice
/-! Prices of all simple shifted halves are grouped by the odd part
of the recipient prime minus one. -/
namespace UnitaryResearch.SemiprimeGoodFibers
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimePrice
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
set_option maxHeartbeats 1700000
def good (n : ℕ) :=others n\bad n
def key (n p : ℕ) :=Half n p-1
def sent (n : ℕ) :=(good n).image (key n)
def oddPart (u : ℕ) :=ordCompl[2] u
def classes (n : ℕ) :=(sent n).image oddPart
def fiber (n c : ℕ) :=(sent n).filter (fun u => oddPart u=c)
theorem source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈good n) :
    p∈others n ∧ Half n p∈others n ∧ (Half n p).Prime ∧
    2*key n p+1=X n p ∧ Half n p=key n p+1 :=by
  obtain ⟨po,live⟩:=mem_sdiff.mp hp
  have pr : (Half n p).Prime :=by by_contra no;exact live (mem_filter.mpr ⟨po,no⟩)
  have r:=routing (mem_sdiff.mp po).1
  exact ⟨po,sends_other hn po pr,pr,by dsimp [key];omega,by dsimp [key];omega⟩
theorem translate {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    gain n (good n)=∏u∈sent n,price u :=by
  have inj : Set.InjOn (key n) (good n:Set ℕ) :=by
    intro p hp q hq eq
    have a:=source hn hp;have b:=source hn hq
    exact ComponentModel.inject (mem_sdiff.mp a.1).1 (mem_sdiff.mp b.1).1 (by have :=a.2.2.2.1;have :=b.2.2.2.1;omega)
  unfold sent;rw [prod_image inj];apply prod_congr rfl
  intro p hp;have x:=(source hn hp).2.2.2.1;unfold price ratio;rw [←x];push_cast;rfl
theorem data {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hit : u∈sent n) :
    2∣u ∧ 3∣oddPart u ∧ 0<oddPart u ∧ u+1∈others n ∧ (u+1).Prime ∧ u≠12 :=by
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hit
  let u:=key n p
  obtain ⟨op,qo,qp,x,qh⟩:=source hn hp
  change 2*u+1=X n p at x;change Half n p=u+1 at qh
  have po:=(mem_sdiff.mp op).1
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase po)
  have p3 : p≠3 :=fun e => (mem_sdiff.mp op).2 (by simp [e])
  have p5 : p≠5 :=fun e => (mem_sdiff.mp op).2 (by simp [e])
  have q3 : Half n p≠3 :=fun e => (mem_sdiff.mp qo).2 (by simp [e])
  have ev:=Nat.odd_iff.mp (qp.odd_of_ne_two (ne_of_mem_erase (mem_sdiff.mp qo).1))
  have ueven : 2∣u :=by omega
  have nz : 0<u :=by have :=qp.two_le;omega
  have notq : ¬3∣u+1 :=fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (qh ▸ d)).symm
  have notx : ¬3∣2*u+1 :=fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow (x ▸ d))).symm
  have div : 3∣u :=by
    have eu:=Nat.mod_add_div u 3
    have bound:=Nat.mod_lt u (by decide : 0<3)
    by_cases z : u%3=0
    · exact Nat.dvd_of_mod_eq_zero z
    · by_cases one : u%3=1
      · exact (notx ⟨2*(u/3)+1,by omega⟩).elim
      · exact (notq ⟨u/3+1,by omega⟩).elim
  have three : 3∣oddPart u :=Nat.dvd_ordCompl_of_dvd_not_dvd (p:=2) div (by decide)
  have ne : u≠12 :=by
    intro eq;have val : X n p=25 :=by omega
    have base:=value_min (mem_of_mem_erase po)
    rw [val,show Nat.minFac 25=5 by decide +kernel] at base;omega
  exact ⟨ueven,three,Nat.ordCompl_pos 2 nz.ne',qh ▸ qo,qh ▸ qp,ne⟩
theorem phase {n c : ℕ} : Spread 2 (fiber n c) :=by
  intro u hu v hv lt
  have a:=Nat.ordProj_mul_ordCompl_eq_self u 2
  have b:=Nat.ordProj_mul_ordCompl_eq_self v 2
  change 2^u.factorization 2*oddPart u=u at a
  change 2^v.factorization 2*oddPart v=v at b
  rw [(mem_filter.mp hu).2] at a;rw [(mem_filter.mp hv).2] at b
  have ab : u.factorization 2<v.factorization 2 :=by
    by_contra! low;have h:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) low);omega
  have le:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) (show u.factorization 2+1 ≤ v.factorization 2 by omega))
  rw [pow_succ] at le;nlinarith only [a,b,le,congrArg (fun z : ℕ => 2*z) a]
theorem lower {n c u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : u∈fiber n c) : 2*c ≤ u :=by
  obtain ⟨us,eq⟩:=mem_filter.mp hu
  have vu:=Nat.prime_two.factorization_pos_of_dvd (by have :=(data hn us).2.2.2.2.1.two_le;omega) (data hn us).1
  have dec:=Nat.ordProj_mul_ordCompl_eq_self u 2
  change 2^u.factorization 2*oddPart u=u at dec
  rw [eq] at dec
  exact dec ▸ Nat.mul_le_mul_right c (Nat.le_self_pow vu.ne' 2)
theorem spaced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (one : (bad n).card ≤ 1) :
    Spread 3 (classes n) :=by
  intro a ha b hb lt
  have reach {c} (hc : c∈classes n) : ∃q∈others n,core q=c :=by
    obtain ⟨u,hit,eq⟩:=mem_image.mp hc
    exact ⟨u+1,(data hn hit).2.2.2.1,by simpa [core,oddPart] using eq⟩
  obtain ⟨p,pm,pa⟩:=reach ha
  obtain ⟨q,qm,qb⟩:=reach hb
  have pg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp pm).1)).two_le
  have ap : 0<a :=pa ▸ Nat.ordCompl_pos 2 (by omega : p-1≠0)
  by_contra! close
  have cap:=(distinct hn ap).trans one
  have aa : a∈(band n a).image core :=mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨pm,by omega⟩,by omega⟩,pa⟩
  have bb : b∈(band n a).image core :=mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨qm,by omega⟩,by omega⟩,qb⟩
  have :=Finset.card_le_one.mp cap a aa b bb;omega
#print axioms spaced
#print axioms data
end UnitaryResearch.SemiprimeGoodFibers
