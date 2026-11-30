import CyclotomicOrders
/-! Count separate prime divisors in a prescribed residue class across the
full set of squarefree divisors of an arbitrary odd binary exponent. -/
namespace UnitaryResearch.SquarefreeWitnessCount
open Finset UnitaryResearch.SquarefreeCyclotomic
set_option maxHeartbeats 1800000

def primes3 (a : ℕ) := (2^a+1).primeFactors.filter (fun p => p%8=3)
def exceptions (a : ℕ) := a.primeFactors.filter (fun p => p%8=3)
noncomputable def halfOrder (p : ℕ) := orderOf (2:ZMod p)/2

theorem count {a : ℕ} (od : Odd a) :
    2^a.primeFactors.card≤(primes3 a).card+(exceptions a).card := by
  let A:=a.primeFactors
  let P:=primes3 a
  let E:=exceptions a
  let f (p : ℕ):=(halfOrder p).primeFactors
  let g (p : ℕ):=(p*halfOrder p).primeFactors
  have sub : A.powerset⊆P.image f ∪ E.image g := by
    intro S hS
    have inc := mem_powerset.mp hS
    have good p (hp : p∈S) : p.Prime ∧ p≠2 := ⟨Nat.prime_of_mem_primeFactors (inc hp),
      fun eq => od.not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors (inc hp))⟩
    have dd : d S∣a := (prod_dvd_prod_of_subset S A id inc).trans (Nat.prod_primeFactors_dvd a)
    obtain ⟨p,pr,pm,pd,_⟩ := CyclotomicOrders.witness good
    have whole := BinaryLayers.seed_lift od dd (CyclotomicOrders.seed good pr pd)
    have hp : p∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,whole,by positivity⟩,pm⟩
    obtain ⟨t,_,order,choice⟩ := CyclotomicOrders.index good pr pd
    have horder : halfOrder p=t := by unfold halfOrder; rw [order]; omega
    rcases choice with pure|⟨ps,impure⟩
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,by change (halfOrder p).primeFactors=S; rw [horder,←pure,factors good]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨inc ps,pm⟩,
        by change (p*halfOrder p).primeFactors=S; rw [horder,←impure,factors good]⟩)
  have card := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  simpa only [card_powerset] using card

#print axioms count
end UnitaryResearch.SquarefreeWitnessCount
