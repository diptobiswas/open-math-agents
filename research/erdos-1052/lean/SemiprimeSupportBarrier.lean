import CofactorSemiprimeProgression
/-! A composite gap in every sequence 1+d*2^j controls all primes with
that fixed odd part once the larger odd parts have been bounded. -/
namespace UnitaryResearch.SemiprimeSupportBarrier
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression
open UnitaryResearch.CoprimeDoubleTrack (atStep collision)
set_option maxHeartbeats 1800000
theorem composite (d M : ℕ) (dp : 0<d) : ∃j : ℕ,M<1+2^j*d ∧ ¬(1+2^j*d).Prime :=by
  let t:=M+1
  let s:=2^t*d+1
  have tp : 0<t :=Nat.succ_pos _
  have large : M<s :=by
    have less:=Nat.lt_two_pow_self (n:=M)
    have higher:=Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [t];omega : M ≤ t)
    have mult:=Nat.le_mul_of_pos_right (2^t) dp;dsimp [s];omega
  have sp : 2 ≤ s :=by dsimp [s];have :=Nat.mul_pos (pow_pos (by decide : 0<2) t) dp;omega
  have even : 2 ∣ 2^t*d :=dvd_mul_of_dvd_left (dvd_pow_self 2 tp.ne') _
  have odd : Odd s :=by rw [Nat.odd_iff];dsimp [s];omega
  let a:=s.totient
  have ap : 0<a :=Nat.totient_pos.mpr (by omega)
  have div:=collision odd sp
  have eq : 1+2^(a+t)*d=atStep s a :=by simp [atStep,s,pow_add,Nat.mul_assoc,Nat.add_comm];ring
  have growth : s<atStep s a :=by
    have h:=Nat.le_self_pow ap.ne' 2
    have lo:=Nat.mul_le_mul_right (s-1) h
    dsimp [atStep];omega
  refine ⟨a+t,eq ▸ large.trans growth,?_⟩
  rw [eq];intro pr
  rcases pr.eq_one_or_self_of_dvd s div with z|z <;> omega
theorem jump {p j d : ℕ} (pg : 2 ≤ p) (c : core p=d) (large : 1+2^j*d<p) :
    2*(1+2^j*d) ≤ p+1 :=by
  let v:=(p-1).factorization 2
  have eq:=Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  change 2^v*core p=p-1 at eq
  rw [c] at eq
  have high : j<v :=by
    by_contra! lo
    have bad:=(Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) lo))
    omega
  have up:=Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) (show j+1 ≤ v by omega))
  rw [pow_succ] at up
  nlinarith only [up,eq,Nat.sub_add_cancel (show 1 ≤ p by omega)]
theorem stage (P r m : ℕ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → Cap n P →
    (∀p∈others n,core p ≤ m+r) → ∀p∈others n,m<core p → p ≤ B :=by
  induction r generalizing m with
  | zero => exact ⟨0,fun n _ _ all p hp above => by have :=all p hp;omega⟩
  | succ r ih =>
    obtain ⟨B,prior⟩:=ih (m+1)
    obtain ⟨j,large,notPrime⟩:=composite (m+1) (P+2*B+5) (by omega)
    let C:=1+2^j*(m+1)
    change P+2*B+5<C at large
    change ¬C.Prime at notPrime
    refine ⟨C,?_⟩
    intro n hn cap all p hp above
    have high q (hq : q∈others n) (hi : m+1<core q) : q ≤ B :=
      prior n hn cap (fun x hx => by have :=all x hx;omega) q hq hi
    let T:=(others n).filter (fun q => core q=m+1 ∧ C<q)
    have send q (hq : q∈T) : Half n q∈T :=by
      obtain ⟨qo,c,sz⟩:=mem_filter.mp hq
      have qpf:=cap q qo (by omega)
      have inside:=sends_other hn qo qpf
      have op:=(mem_sdiff.mp qo).1
      have qg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase op)).two_le
      have eg:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
      have pow:=Nat.le_self_pow (by omega : n.factorization q≠0) q
      have row:=(routing op).2
      change 1+q^n.factorization q=2*Half n q at row
      have cross : 2*C ≤ q+1 :=jump qg c sz
      have up : C<Half n q :=by
        by_contra! small
        have e : Half n q=C :=by omega
        exact notPrime (e ▸ qpf)
      have inc:=grow qo
      have pg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp inside).1)).two_le
      have cp : 0<core (Half n q) :=Nat.ordCompl_pos 2 (by omega)
      have lo:=Nat.le_of_dvd cp inc
      have next : core (Half n q)=m+1 :=by
        by_contra! ne
        have b:=high _ inside (by omega)
        omega
      exact mem_filter.mpr ⟨inside,next,up⟩
    have empty : T=∅ :=empty_of_stable (filter_subset ..) send
    by_contra! bad
    have eq : core p=m+1 :=by
      by_contra! ne
      have :=high p hp (by omega);omega
    have inside : p∈T :=mem_filter.mpr ⟨hp,eq,bad⟩
    rw [empty] at inside;exact Finset.notMem_empty _ inside
theorem bounded (P : ℕ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → Cap n P →
    ∀p∈n.primeFactors,p ≤ B :=by
  obtain ⟨B,all⟩:=stage P P 0
  refine ⟨B+5,?_⟩
  intro n hn cap p hp
  by_cases low : p ≤ 5
  · omega
  · have mem : p∈others n :=mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,hp⟩,by simp only [mem_insert,mem_singleton,not_or];omega⟩
    have pos : 0<core p :=Nat.ordCompl_pos 2 (by omega)
    have :=all n hn cap (fun q hq => by simpa using core_bound hn cap hq) p mem pos
    omega
theorem finite (P : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Cap n P}.Finite :=by
  obtain ⟨B,bound⟩:=bounded P
  apply ((Set.finite_Iic (B+1)).biUnion (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)).subset
  rintro n ⟨hn,cap⟩
  have sub : n.primeFactors⊆Finset.range (B+1) :=fun q hq => mem_range.mpr (by have :=bound n hn cap q hq;omega)
  exact Set.mem_biUnion (x:=n.primeFactors.card) (by simpa using card_le_card sub) ⟨hn,rfl⟩
theorem assigned_iff : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 ↔
    ∃P,∀n,Erdos1052.IsUnitaryPerfect n → Cap n P :=by
  rw [Equivalence.assigned_iff_finite]
  constructor
  · intro all
    obtain ⟨F,hF⟩:=all.exists_finset
    refine ⟨F.sup id,fun n hn p hp big => ?_⟩
    have db:=Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1))
    have le:=Finset.le_sup (f:=id) ((hF n).mpr hn)
    change n ≤ F.sup id at le;omega
  · rintro ⟨P,h⟩;exact (finite P).subset (fun n hn => ⟨hn,h n hn⟩)
#print axioms bounded
#print axioms finite
#print axioms assigned_iff
end UnitaryResearch.SemiprimeSupportBarrier
