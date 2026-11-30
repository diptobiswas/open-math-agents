import CyclotomicValuation
import FiveCharacter
/-! Odd-valuation witnesses and a lower bound for the exponent of five when
five is the only shared odd prime. -/
namespace UnitaryResearch.CyclotomicCounts
open Finset UnitaryResearch.SquarefreeCyclotomic UnitaryResearch.SquarefreeWitnessCount
open UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
set_option maxHeartbeats 2200000
def outside (a : ℕ) := (primes3 a).filter (fun p => ¬p∣a ∧ Odd ((2^a+1).factorization p))

theorem outside_count {a : ℕ} (od : Odd a) :
    2^a.primeFactors.card≤(outside a).card+2*(exceptions a).card := by
  let A:=a.primeFactors
  let E:=exceptions a
  let f (p : ℕ):=(halfOrder p).primeFactors
  let g (p : ℕ):=(p*halfOrder p).primeFactors
  have sub : A.powerset⊆(outside a).image f ∪ (E.image f ∪ E.image g) := by
    intro S hS
    have inc := mem_powerset.mp hS
    have good p (hp : p∈S) : p.Prime ∧ p≠2 := ⟨Nat.prime_of_mem_primeFactors (inc hp),
      fun eq => od.not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors (inc hp))⟩
    have dd : d S∣a := (prod_dvd_prod_of_subset S A id inc).trans (Nat.prod_primeFactors_dvd a)
    obtain ⟨p,pr,pm,pd,vd⟩ := CyclotomicOrders.witness good
    have whole := BinaryLayers.seed_lift od dd (CyclotomicOrders.seed good pr pd)
    have hp : p∈primes3 a := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,whole,by positivity⟩,pm⟩
    obtain ⟨t,_,order,choice⟩ := CyclotomicOrders.index good pr pd
    have horder : halfOrder p=t := by unfold halfOrder; rw [order]; omega
    rcases choice with pure|⟨ps,impure⟩
    · have correct : f p=S := by change (halfOrder p).primeFactors=S; rw [horder,←pure,factors good]
      by_cases pa : p∣a
      · have pe : p∈E := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pa,od.pos.ne'⟩,pm⟩
        exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p,pe,correct⟩))
      · have va := CyclotomicValuation.exact od good dd pr pm pa pd
        exact mem_union_left _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,pa,va ▸ vd⟩,correct⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨inc ps,pm⟩,
        by change (p*halfOrder p).primeFactors=S; rw [horder,←impure,factors good]⟩))
  have left:=card_le_card sub
  rw [card_powerset] at left
  have u := card_union_le ((outside a).image f) (E.image f ∪ E.image g)
  have v := card_union_le (E.image f) (E.image g)
  have a1 := card_image_le (s:=outside a) (f:=f)
  have a2 := card_image_le (s:=E) (f:=f)
  have a3 := card_image_le (s:=E) (f:=g)
  change 2^A.card≤(outside a).card+2*E.card
  omega

theorem supplier_budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime) (pn : p≠2) :
    (suppliers n p).card≤n.factorization p := by
  let S:=suppliers n p
  have one : (∑ q∈S,1)≤∑ q∈S,(1+X n q).factorization p := sum_le_sum (fun q hq =>
    pr.factorization_pos_of_dvd (by positivity) (mem_filter.mp hq).2)
  have sub : S⊆n.primeFactors := filter_subset ..
  have big := sum_le_sum_of_subset_of_nonneg sub (f:=fun q => (1+X n q).factorization p) (fun _ _ _ => Nat.zero_le _)
  have bal := congrArg (fun v : ℕ => v.factorization p) (UnitaryResearch.unitary_product hn)
  change (∏ q∈n.primeFactors,(1+X n q)).factorization p=(2*n).factorization p at bal
  rw [Nat.factorization_prod (fun _ _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dp => pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dp)),zero_add] at bal
  calc
    _ = ∑ _q∈S,(1:ℕ) := by simp [S]
    _ ≤ _ := (one.trans big).trans_eq bal

theorem five {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a)
    (od : Odd a) (sole : shared n={5}) :
    2^a.primeFactors.card≤n.factorization 5+1+2*(exceptions a).card := by
  have sub : (outside a).erase 3 ⊆ suppliers n 5 := by
    intro p hp
    obtain ⟨p3,hp⟩ := mem_erase.mp hp
    obtain ⟨ib,_,oddVal⟩ := mem_filter.mp hp
    obtain ⟨pf,pm⟩ := mem_filter.mp ib
    obtain ⟨pr,dp,_⟩ := Nat.mem_primeFactors.mp pf
    have shift : 1+X n 2=2^a+1 := by rw [X,ea,add_comm]
    have n2 : p≠2 := by omega
    have p5 : p≠5 := by omega
    have whole := (pr.dvd_mul.mp (dp.trans (shift ▸ SieveConstraints.shifted_component_dvd hn (two hn)))).resolve_left
      (fun f => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp f))
    have see := Nat.mem_primeFactors.mpr ⟨pr,whole,hn.2.ne'⟩
    have va := UnitaryClosure.local_fact hn (two hn) pr n2 (shift ▸ dp) (by simpa [sole] using p5)
    rw [shift] at va
    have out := FiveCharacter.base_class hn (ea ▸ od) sole (mem_erase.mpr ⟨n2,see⟩) p3 pm (va ▸ oddVal)
    exact mem_filter.mpr ⟨see,out.2⟩
  have b := (card_le_card sub).trans (supplier_budget hn (by decide : Nat.Prime 5) (by decide))
  have o := outside_count od
  have h := card_erase_le (s:=outside a) (a:=3)
  by_cases t : 3∈outside a
  · have e:=card_erase_add_one t
    omega
  · rw [erase_eq_of_notMem t] at b
    omega

#print axioms outside_count
#print axioms five
end UnitaryResearch.CyclotomicCounts
