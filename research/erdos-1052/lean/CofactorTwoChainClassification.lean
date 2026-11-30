import CofactorTwoChainEnvelope
/-! Complete classification when the sorted odd exact powers split into
two consecutive ordinary divisor chains. -/
namespace UnitaryResearch.CofactorTwoChainClassification
open Nat Finset UnitaryResearch.ComponentModel
open UnitaryResearch.CoprimeChainAbundancy (Rel gain weightBound)
open UnitaryResearch.SparseKernel (weight)
open UnitaryResearch.SparseState (abund)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti)
set_option maxHeartbeats 2000000
def Two (n : ℕ) :=∃A B : List ℕ,A++B=(P n).sort (· ≤ ·) ∧ A.IsChain Rel ∧ B.IsChain Rel
private theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {z : ℕ} (hz : z∈P n)
    (dv : 4∣1+z) : (O n).card ≤ n.factorization 2 :=by
  obtain ⟨p,pm,rfl⟩:=mem_image.mp hz
  let V (q : ℕ):=(1+X n q).factorization 2
  have positive q (qm : q∈O n) : 1 ≤ V q :=by
    have ox:=(component (mem_image.mpr ⟨q,qm,rfl⟩ : X n q∈P n)).1
    apply Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+X n q≠0)
    have :=Nat.odd_iff.mp ox;omega
  have extra : 2 ≤ V p :=(Nat.prime_two.pow_dvd_iff_le_factorization (n:=1+X n p) (by positivity) (k:=2)).mp dv
  have num:=Finset.sum_le_sum (s:=(O n).erase p) (f:=fun _ => 1) (g:=V) (fun q h => positive _ (mem_of_mem_erase h))
  simp only [sum_const,nsmul_eq_mul,mul_one] at num
  have row:=Finset.sum_erase_add (O n) V pm
  have size:=card_erase_add_one pm
  have sum:=BinarySlack.balance hn
  change ((O n).erase p).card+1=(O n).card at size
  change (∑q∈(O n).erase p,V q)+V p=∑q∈O n,V q at row
  change (∑q∈O n,V q)=1+n.factorization 2 at sum
  rw [sum] at row
  change ((O n).erase p).card≤∑q∈(O n).erase p,V q at num
  omega
private theorem top {n : ℕ} {L : List ℕ} {m : ℕ} (sub : ∀x∈L,x∈P n) (ch : L.IsChain Rel)
    (floor : ∀x∈L,m ≤ x) (mg : 2 ≤ m) : gain L ≤ weight m :=by
  cases L with
  | nil =>
    have mq : (2:ℚ) ≤ m :=by exact_mod_cast mg
    change (1:ℚ) ≤ ((m:ℚ)+1)/(m-1)
    apply (one_le_div (by linarith)).mpr;linarith
  | cons x xs => exact (weightBound sub ch).le.trans (B_anti (by omega) (floor x (by simp)))
private theorem gain_nonneg (L : List ℕ) : 0 ≤ gain L :=by unfold gain;apply List.prod_nonneg;intro x h;obtain ⟨z,_,rfl⟩:=List.mem_map.mp h;positivity
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (group : Two n) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 :=by
  obtain ⟨A,B,eq,ca,cb⟩:=group
  have sub (t) (h : t∈A++B) : t∈P n :=(mem_sort _).mp (eq ▸ h)
  have so : (A++B).Pairwise (·<·) :=by rw [eq];exact (P n).sortedLT_sort.pairwise
  have bound:=CofactorTwoChainEnvelope.two A B sub so ca cb
  have e : gain A*gain B=abund (P n) :=by
    calc _=gain (A++B) :=by simp [gain]
         _=abund (P n) :=by
           rw [eq];unfold gain abund
           change _=((P n).val.map (fun x : ℕ => 1+1/(x:ℚ))).prod
           rw [←(P n).sort_eq (· ≤ ·)];rfl
  have b:=balance hn
  rw [←e] at b
  have nonneg:=mul_nonneg (gain_nonneg A) (gain_nonneg B)
  have ag : n.factorization 2 ≤ 8 :=by
    by_contra! high
    have lo:=pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 9 ≤ n.factorization 2 by omega)
    have inv:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^9) lo
    have bad:=mul_le_mul (add_le_add_left inv 1) bound.le nonneg (by norm_num)
    rw [add_comm (1/(2:ℚ)^n.factorization 2) 1,b] at bad;norm_num at bad
  have cnt:=OddNine.count hn
  have sz:=card_erase_add_one (ComponentModel.two hn)
  change (O n).card+1=n.primeFactors.card at sz
  have rank : n.primeFactors.card ≤ 9 :=by
    by_contra! high
    have a8 : n.factorization 2=8 :=by omega
    have no3 : 3∉P n :=fun hm => by have :=budget hn hm (by decide);omega
    have no7 : 7∉P n :=fun hm => by have :=budget hn hm (by decide);omega
    have sa (t) (h : t∈A) :=sub t (List.mem_append_left _ h)
    have sb (t) (h : t∈B) :=sub t (List.mem_append_right _ h)
    have floor {t : ℕ} (hm : t∈P n) : 5 ≤ t ∧ (t≠5 → 9 ≤ t) :=by
      have :=(component hm).2.2;have :=Nat.odd_iff.mp (component hm).1
      have n3 : t≠3 :=fun h => no3 (h ▸ hm)
      have n7 : t≠7 :=fun h => no7 (h ▸ hm)
      omega
    have cap : gain A*gain B ≤ 15/8 :=by
      by_cases five : 5∈A
      · have other (t) (ht : t∈B) : 9 ≤ t :=(floor (sb t ht)).2 (by have :=(List.pairwise_append.mp so).2.2 _ five _ ht;omega)
        have m:=mul_le_mul (top sa ca (fun t ht => (floor (sa t ht)).1) (by decide : 2 ≤ 5)) (top sb cb other (by decide)) (gain_nonneg _) (by norm_num [weight])
        norm_num [weight] at m;exact m
      · have other (t) (ht : t∈A) : 9 ≤ t :=(floor (sa t ht)).2 (fun h => five (h ▸ ht))
        have m:=mul_le_mul (top sa ca other (by decide)) (top sb cb (fun t ht => (floor (sb t ht)).1) (by decide : 2 ≤ 5)) (gain_nonneg _) (by norm_num [weight])
        norm_num [weight] at m;exact m
    rw [a8] at b;norm_num at b;linarith
  by_cases four : 4 ≤ n.primeFactors.card
  · exact Or.inr (Or.inr (Or.inr (OMA.Helpers.upq1052_main n hn four rank)))
  · have inc : (CofactorBalance.cof n).primeFactors⊆O n :=fun _ h => CofactorPairModel.base hn h
    exact CofactorTwo.classify hn (by have :=card_le_card inc;omega)
theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ Two n) ↔ n=6 ∨ n=60 ∨ n=90 ∨ n=87360 :=by
  constructor
  · rintro ⟨hn,h⟩;exact classify hn h
  · intro yes
    have perfect:=(CofactorTwo.iff.mpr yes).1
    refine ⟨perfect,?_⟩
    rcases yes with h|h|h|h
    · exact ⟨[],_,rfl,by simp,(CoprimeChainAbundancy.iff.mpr (Or.inl h)).2⟩
    · exact ⟨[],_,rfl,by simp,(CoprimeChainAbundancy.iff.mpr (Or.inr (Or.inl h))).2⟩
    · exact ⟨[],_,rfl,by simp,(CoprimeChainAbundancy.iff.mpr (Or.inr (Or.inr h))).2⟩
    · subst n
      let L : List ℕ:=[3,5,7,13]
      have p : P 87360=L.toFinset :=by decide +kernel
      have sorted : L.toFinset.sort (·≤·)=L :=(List.toFinset_sort (·≤·) (by decide : L.Nodup)).mpr (by decide)
      exact ⟨[3,5],[7,13],by rw [p,sorted];rfl,by decide,by decide⟩
#print axioms iff
#print axioms classify
end UnitaryResearch.CofactorTwoChainClassification
