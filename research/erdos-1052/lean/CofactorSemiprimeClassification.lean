import SemiprimeClosedCycles
import CofactorTwoChainClassification
import CofactorLinkBudget
/-! Exact classification when each odd shifted exact component has at
most two prime factors with multiplicity. -/
namespace UnitaryResearch.CofactorSemiprimeClassification
open Nat Finset ArithmeticFunction UnitaryResearch.ComponentModel
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 1800000
def Half (n p : ℕ) := (1+X n p)/2
def Semi (n : ℕ) := ∀p∈O n,Ω (1+X n p) ≤ 2
theorem routing {n p : ℕ} (op : p∈O n) :
    2≤Half n p ∧ 1+X n p=2*Half n p :=by
  have info:=component (mem_image.mpr ⟨p,op,rfl⟩ : X n p∈P n)
  have :=Nat.odd_iff.mp info.1;have :=info.2.2;unfold Half;omega
theorem prime {n p : ℕ} (h : Semi n) (op : p∈O n) : (Half n p).Prime :=by
  obtain ⟨qg,qh⟩:=routing op
  have cap:=h p op
  rw [qh,cardFactors_mul (by decide) (by omega),cardFactors_apply_prime Nat.prime_two] at cap
  exact cardFactors_eq_one_iff_prime.mp (by have :=cardFactors_pos_iff_one_lt.mpr (show 1<Half n p from qg);omega)
def others (n : ℕ) := O n \ {3,5}
theorem sends_other {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈others n)
    (qprime : (Half n p).Prime) : Half n p∈others n :=by
  let T:=others n
  let f:=Half n
  have bo {p : ℕ} (hp : p∈T) : p∈O n :=(mem_sdiff.mp hp).1
  have outside {p : ℕ} (hp : p∈T) : p≠3 ∧ p≠5 :=by
    have a:=(mem_sdiff.mp hp).2
    simpa only [mem_insert,mem_singleton,not_or] using a
  obtain ⟨_,r⟩:=routing (bo hp)
  change 1+X n p=2*f p at r
  have min:=value_min (mem_of_mem_erase (bo hp))
  have away : f p≠2 ∧ f p≠3 ∧ f p≠5 :=by
    have forbid {q u : ℕ} (eq : f p=q) (v : X n p=u) : p=u.minFac :=v ▸ min.symm
    refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
    · have v:=forbid e (show X n p=3 by omega)
      exact (outside hp).1 (v.trans (by decide +kernel))
    · have v:=forbid e (show X n p=5 by omega)
      exact (outside hp).2 (v.trans (by decide +kernel))
    · have v:=forbid e (show X n p=9 by omega)
      exact (outside hp).1 (v.trans (by decide +kernel))
  have dv : f p∣1+X n p :=r ▸ dvd_mul_left ..
  have dn:=(qprime.dvd_mul.mp (dv.trans (SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase (bo hp))))).resolve_left
    (fun d => away.1 ((Nat.prime_dvd_prime_iff_eq qprime Nat.prime_two).mp d))
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨away.1,Nat.mem_primeFactors.mpr ⟨qprime,dn,hn.2.ne'⟩⟩,
    by simpa only [mem_insert,mem_singleton,not_or] using away.2⟩
theorem empty_of_stable {n : ℕ} {T : Finset ℕ} (sub : T⊆others n)
    (send : ∀p∈T,Half n p∈T) : T=∅ :=by
  let f:=Half n
  have bo {p : ℕ} (hp : p∈T) : p∈O n :=(mem_sdiff.mp (sub hp)).1
  have no3 {p : ℕ} (hp : p∈T) : p≠3 :=fun eq => (mem_sdiff.mp (sub hp)).2 (by simp [eq])
  have base {p : ℕ} (hp : p∈T) : p.Prime :=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (bo hp))
  have inj : Set.InjOn f (T:Set ℕ) :=by
    intro p hp q hq same
    have a:=(routing (bo hp)).2;have b:=(routing (bo hq)).2
    change Half n p=Half n q at same
    exact inject (bo hp) (bo hq) (by omega)
  have sub : T.image f⊆T :=by intro q hq;obtain ⟨p,hp,rfl⟩:=mem_image.mp hq;exact send p hp
  have eq : T.image f=T :=eq_of_subset_of_card_le sub (Finset.card_image_of_injOn inj).ge
  exact SemiprimeClosedCycles.empty (e:=n.factorization) (f:=f) (fun _ hp => base hp)
    (fun p hp => by have :=(base hp).two_le;have :=no3 hp;have :=ne_of_mem_erase (bo hp);omega)
    (fun p hp => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase (bo hp)))
    eq inj (fun p hp => by simpa only [X,Nat.add_comm 1] using (routing (bo hp)).2)
theorem closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Semi n) : others n=∅ :=
  empty_of_stable (fun _ hm => hm) (fun _ hp => sends_other hn hp (prime h (mem_sdiff.mp hp).1))
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Semi n) : n=6 ∨ n=60 ∨ n=90 :=by
  have empty:=closed hn h
  have inc : O n⊆{3,5} :=by
    intro p op;by_contra no
    have hit : p∈others n :=mem_sdiff.mpr ⟨op,no⟩
    rw [empty] at hit;exact Finset.notMem_empty _ hit
  have co : (CofactorBalance.cof n).primeFactors⊆O n :=fun _ hp => CofactorPairModel.base hn hp
  have sz:=card_le_card (co.trans inc)
  have cap : (CofactorBalance.cof n).primeFactors.card≤2 :=by simpa using sz
  rcases CofactorTwo.classify hn cap with a|b|c|d
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)
  · subst n;exact (by have m:=inc (show 7∈O 87360 by decide +kernel);simp at m : False).elim
theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ Semi n) ↔ n=6 ∨ n=60 ∨ n=90 :=by
  constructor
  · rintro ⟨hn,h⟩;exact classify hn h
  · intro z
    have hn:=(CoprimeChainAbundancy.iff.mpr z).1
    refine ⟨hn,?_⟩
    rcases z with rfl|rfl|rfl <;> unfold Semi <;> decide +kernel
#print axioms iff
#print axioms classify
end UnitaryResearch.CofactorSemiprimeClassification
