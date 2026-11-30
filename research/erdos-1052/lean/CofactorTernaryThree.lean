import CofactorTernaryLoss
import CofactorTernaryWeights
import CofactorEight
/-! With at most three odd cofactor primes and no factor three in the
cofactor, the complete list consists of six. -/
namespace UnitaryResearch.CofactorTernaryThree
open Nat Finset UnitaryResearch.CofactorTernary UnitaryResearch.CofactorTernaryWeights UnitaryResearch.CofactorEuler UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
def first : Finset ℕ:={5,7,11,13}
private theorem table : ∀ B∈first.powerset,B.card≤3 →
    (factor 17^(3-B.card)*(∏p∈B,factor p)-1)/2+(∑p∈B,plus p)+(3-B.card:ℕ)/18 < (3/8:ℚ)+∑p∈B,debit p := by
  decide +kernel
theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yes : 3∣n) (no : ¬3∣cof n)
    (ag : 8≤n.factorization 2) (few : (cof n).primeFactors.card≤3) : False := by
  let S:=(cof n).primeFactors
  let B:=S∩first
  let U:=S\B
  have oa:=odd_a hn yes no
  have ord:=ordin no
  have sub : extra n⊆S := fun p hp => (extra_base hn oa no hp).1
  have e1:=sum_le_sum (s:=extra n) (f:=fun p => (1:ℚ)/(1+X n p)) (g:=plus) (fun p hp => by
    obtain ⟨base,cls⟩:=extra_base hn oa no hp
    have b:=CofactorPairModel.base hn base
    have lo:=Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase b);omega : n.factorization p≠0) p
    have pq : (p:ℚ)≤X n p := by exact_mod_cast lo
    unfold plus;rw [if_pos cls]
    apply one_div_le_one_div_of_le (by positivity);linarith)
  have e2:=sum_le_sum_of_subset_of_nonneg (f:=plus) sub (fun p _ _ => plus_pos p)
  have tot:=sum_sdiff (f:=fun p => (1:ℚ)/(1+X n p)) (show ordinary n⊆away n from filter_subset ..)
  change (∑p∈extra n,(1:ℚ)/(1+X n p))+(∑p∈ordinary n,(1:ℚ)/(1+X n p))=∑p∈away n,(1:ℚ)/(1+X n p) at tot
  have mass:=CofactorTernaryLoss.lower hn yes no ag
  have bs : B⊆S := inter_subset_left
  have bf : B⊆first := inter_subset_right
  have bc : B.card≤3 := (card_le_card bs).trans few
  have uc : U.card≤3-B.card := by have :=card_sdiff_add_card_eq_card bs;change U.card+B.card=S.card at this;change S.card≤3 at few;omega
  have pg p (hp : p∈U) : 17≤p := by
    obtain ⟨ps,out⟩:=mem_sdiff.mp hp
    have pr:=Nat.prime_of_mem_primeFactors ps
    have pn:=ne_of_mem_erase (CofactorPairModel.base hn ps)
    have p3 : p≠3 := fun eq => no (eq ▸ Nat.dvd_of_mem_primeFactors ps)
    have skip : p∉first := fun k => out (mem_inter.mpr ⟨ps,k⟩)
    by_contra! small
    interval_cases p <;> first | contradiction | exact skip (by decide +kernel) | exact (by decide +kernel : ¬Nat.Prime _) pr
  have uplus:=sum_le_sum (s:=U) (f:=plus) (g:=fun _ => (1/18:ℚ)) (fun p hp => by
    have pq : (17:ℚ)≤p := by exact_mod_cast pg p hp
    unfold plus;split
    · apply one_div_le_one_div_of_le (by norm_num);linarith
    · norm_num)
  simp only [sum_const,nsmul_eq_mul] at uplus
  have ucq : (U.card:ℚ)≤((3-B.card:ℕ):ℚ) := by exact_mod_cast uc
  have psplit:=sum_sdiff (f:=plus) bs
  change (∑p∈U,plus p)+(∑p∈B,plus p)=∑p∈S,plus p at psplit
  have df:=sum_le_sum_of_subset_of_nonneg (f:=debit) bs (fun p _ _ => debit_pos p)
  have ub : (∏p∈U,factor p)≤factor 17^(3-B.card) := by
    calc _≤∏p∈U,factor 17 := by
           apply prod_le_prod
           · intro p hp;unfold factor;have lim:=pg p hp;apply div_nonneg (by positivity);exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
           · intro p hp;exact decreasing (by decide) (pg p hp)
         _=_^U.card := prod_const _
         _≤_ := pow_le_pow_right₀ (by norm_num [factor]) uc
  have bpos : 0≤∏p∈B,factor p := prod_nonneg (fun p hp => by
    unfold factor;have lo:=(Nat.prime_of_mem_primeFactors (bs hp)).two_le;apply div_nonneg (by positivity);exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))
  have eu:=CofactorEuler.bound (positive n)
  have eub:=mul_le_mul_of_nonneg_right ub bpos
  have spl:=prod_sdiff (f:=factor) bs
  change (∏p∈U,factor p)*(∏p∈B,factor p)=∏p∈S,factor p at spl
  rw [spl] at eub
  have tb:=table B (mem_powerset.mpr bf) bc
  change _≤∏p∈S,factor p at eu
  change _+(∑p∈S,debit p)≤_ at ord
  linarith only [e1,e2,ord,tot,mass,uplus,ucq,psplit,df,eu,eub,tb]

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ ¬3∣cof n ∧ (cof n).primeFactors.card≤3) ↔ n=6 := by
  constructor
  · rintro ⟨hn,no,few⟩
    by_cases yes : 3∣n
    · by_cases ag : 8≤n.factorization 2
      · exact (impossible hn yes no ag few).elim
      · have cap:=OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
        rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at cap
        by_cases four : 4≤n.primeFactors.card
        · have eq:=OMA.Helpers.upq1052_main n hn four (by omega)
          subst n;exact (no (by decide +kernel)).elim
        · have inc : (cof n).primeFactors⊆O n := fun _ ht => CofactorPairModel.base hn ht
          have bd:=card_le_card inc
          have ct:=card_erase_add_one (two hn)
          change (O n).card+1=n.primeFactors.card at ct
          rcases CofactorTwo.classify hn (by omega) with h|h|h|h
          · exact h
          all_goals subst n;exact (no (by decide +kernel)).elim
    · have :=CofactorEight.eight hn yes;omega
  · rintro rfl
    exact ⟨(CofactorOne.iff.mpr (Or.inl rfl)).1,by decide +kernel,by decide +kernel⟩
#print axioms iff
end UnitaryResearch.CofactorTernaryThree
