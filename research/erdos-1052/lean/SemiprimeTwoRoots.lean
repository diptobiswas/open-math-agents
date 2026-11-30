import SemiprimeTwoSmallFactors
/-! Exact low exceptional primes forced by the product and the unique supplier of three. -/
namespace UnitaryResearch.SemiprimeTwoRoots
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeTwoSmallFactors
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
open UnitaryResearch.SplitModel (suppliers)
set_option maxHeartbeats 1800000

theorem noThree {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (a : n.factorization 3=1) (b : n.factorization 5=1) (op : p∈others n) :
    ¬3∣1+X n p :=by
  intro dv
  have budget:=(CyclotomicCounts.supplier_budget hn Nat.prime_three (by decide)).trans a.le
  have p5 : 5∈n.primeFactors :=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,b];decide
  have five : 5∈suppliers n 3 :=mem_filter.mpr ⟨p5,by norm_num [X,b]⟩
  have actual : p∈suppliers n 3 :=mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp op).1,dv⟩
  have eq:=Finset.card_le_one.mp budget p actual 5 five
  exact (mem_sdiff.mp op).2 (by simp [eq])

theorem possible {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (a : n.factorization 3=1) (b : n.factorization 5=1) (pm : p∈bad n) (low : X n p≤36) :
    (p=7 ∨ p=19 ∨ p=31) ∧ n.factorization p=1 :=by
  have op:=(mem_filter.mp pm).1
  obtain ⟨pg,ep,le⟩:=info op
  have one : n.factorization p=1 :=by
    by_contra no
    have sq : p^2≤X n p :=Nat.pow_le_pow_right (by omega) (by omega)
    have out:=Nat.pow_le_pow_left pg 2
    norm_num at out;omega
  have val : X n p=p :=by simp [X,one]
  rw [val] at low
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp op).1)
  have bad:=(mem_filter.mp pm).2
  have no:=noThree hn a b op
  rw [val] at no
  unfold Half at bad;rw [val] at bad
  refine ⟨?_,one⟩
  interval_cases p <;> first | decide +kernel | contradiction

theorem small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) : ∃p∈bad n,X n p≤36 :=by
  by_contra! no
  have raise p (hp : p∈bad n) : 39≤X n p :=by
    have low:=no p hp
    have op:=(mem_sdiff.mp (mem_filter.mp hp).1).1
    have odd:=Nat.odd_iff.mp (component (mem_image_of_mem (X n) op)).1
    have bad:=(mem_filter.mp hp).2
    have n37 : X n p≠37 :=by intro xx;unfold Half at bad;rw [xx] at bad;exact bad (by decide)
    omega
  have lim:=prod_le_prod (s:=bad n) (f:=fun p => ratio (X n p)) (g:=fun _ => ratio 39)
    (fun p _ => by unfold ratio;positivity) (fun p hp => ranti (by decide) (raise p hp))
  rw [prod_const] at lim
  have le:=pow_le_pow_right₀ (by norm_num [ratio] : 1≤ratio 39) two
  have sm:=CofactorOneExceptionalShift.small_primes (n:=n)
  have c:=mass hn two high (by norm_num) (by norm_num [ratio]) sm (lim.trans le)
  norm_num [ratio] at c

theorem seven {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) (bm : b∈bad n) (big : 1000<b) :
    7∈bad n ∧ n.factorization 7=1 ∧ n.factorization 3=1 ∧ n.factorization 5=1 :=by
  obtain ⟨_,_,bp⟩:=info (mem_filter.mp bm).1
  obtain ⟨a,f⟩:=exact35 hn two high bm (by omega)
  have hit : ∃p∈(bad n).erase b,X n p≤18 :=by
    by_contra! no
    have z:=badPair two bm (by decide : 0<19) (fun p hp => no p hp)
    have top:=z.trans (mul_le_mul_of_nonneg_right (ranti (by decide : 0<1001) (by omega : 1001≤X n b))
      (by unfold ratio;positivity))
    have c:=mass hn two high (by norm_num) (by norm_num [ratio]) (CofactorOneExceptionalShift.small_primes (n:=n)) top
    norm_num [ratio] at c
  obtain ⟨p,pm,sm⟩:=hit
  have pm':=mem_of_mem_erase pm
  obtain ⟨choices,ep⟩:=possible hn a f pm' (by omega)
  have le:=(info (mem_filter.mp pm').1).2.2
  have eq : p=7 :=by omega
  exact ⟨eq ▸ pm',eq ▸ ep,a,f⟩

#print axioms possible
#print axioms seven
end UnitaryResearch.SemiprimeTwoRoots
