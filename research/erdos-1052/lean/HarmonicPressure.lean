import SmoothMass
import ThreeFreeForest

/-! A lower bound on the reciprocal sum of repeated odd primes in any three-free
unitary perfect number. It applies to arbitrarily many repeated prime factors. -/
namespace UnitaryResearch.HarmonicPressure
open Finset UnitaryResearch.PrimeForest UnitaryResearch.SmoothMass UnitaryResearch.PrimePowerBranch
open UnitaryResearch.NoSingleRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mersenne_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq branch_none)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound weight_eq)
set_option maxHeartbeats 1000000

theorem small_weights (R : Finset ℕ) (x : ℕ → ℚ) (pos : ∀ p, 0≤x p) (s : ℚ)
    (b : ∑ p ∈ R, x p ≤ s) (hs : s<1) :
    ∏ p ∈ R, (1+x p) ≤ 1/(1-s) := by
  classical
  have le (T : Finset ℕ) : (1-∑ p ∈ T, x p)*(∏ p ∈ T, (1+x p)) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T out ih =>
      rw [sum_insert out,prod_insert out,←mul_assoc]
      have drop : (1-(x p+∑ q ∈ T,x q))*(1+x p) ≤ 1-∑ q ∈ T,x q := by
        nlinarith [mul_nonneg (pos p) (sum_nonneg fun q (_ : q ∈ T) => pos q),sq_nonneg (x p)]
      exact (mul_le_mul_of_nonneg_right drop (prod_nonneg fun q _ => by linarith [pos q])).trans ih
  apply (le_div_iff₀ (by linarith)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-s ≤ 1-∑ p ∈ R,x p)
    (prod_nonneg fun q _ => by linarith [pos q])).trans (le R)

theorem forest_sum_general (R L : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p ∧ p≠2)
    (hL : ∀ q ∈ L, Nat.Prime q ∧ 4≤q ∧ ∀ c, Nat.Prime c → c≠2 → c ∣ q+1 → c∈R)
    (s t : ℚ) (s0 : 0 ≤ s) (s1 : s < 1) (st : 2*s/(1-s) ≤ t) (t1 : t < 1)
    (budget : ∑ p ∈ R, (1:ℚ)/p ≤ s) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ (145/100)*(1/(1-t)) := by
  classical
  let N := L.sup id+1
  let T := evenSmooth R N
  let pred (q : ℕ) := ∃ p ∈ R, p∣q+1
  let M := L.filter (fun q => ¬ pred q)
  let U := L.filter pred
  have shift (q) (hq : q ∈ L) : q+1 ∈ T := by
    obtain ⟨hp,big,all⟩ := hL q hq
    have ev : 2∣q+1 := by rcases hp.eq_two_or_odd with he|ho <;> omega
    have cap : q≤L.sup id := le_sup (f:=id) hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [N]; omega⟩,ev,
      fun c hc ne => all c (Nat.prime_of_mem_primeFactors hc) ne (Nat.dvd_of_mem_primeFactors hc)⟩
  have subs : U.image (fun q=>q+1) ⊆ mixed R T := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨shift q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have mass := (mixed_bound_general R N hR s s0 s1 budget).trans st
  have um : ∑ q ∈ U, (2:ℚ)/(q+1) ≤ t := by
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (2:ℚ)/d) subs (fun _ _ _ => by positivity)
    rw [sum_image (by intro x _ y _ e; change x+1=y+1 at e; omega)] at le
    simpa only [Nat.cast_add,Nat.cast_one] using le.trans mass
  have up := ForestGeometry.union_product (L:=U) (fun q hq => by have := (hL q (mem_filter.mp hq).1).2.1; omega) _ um t1
  let B (q : ℕ) : ℚ := if q=3 then 1 else ((q:ℚ)+1)/(q-1)
  have eq q (hq : q ∈ M) : B q = ((q:ℚ)+1)/(q-1) := by
    have := (hL q (mem_filter.mp hq).1).2.1
    simp [B,show q≠3 by omega]
  have mm := mersenne_bound B M (fun q hq => (hL q (mem_filter.mp hq).1).1) (by
    intro q hq
    obtain ⟨hq,out⟩ := mem_filter.mp hq
    exact ⟨(q+1).factorization 2,lone_two (by omega) (fun p hp dvd => by
      by_contra ne
      exact out ⟨p,(hL q hq).2.2 p hp ne dvd,dvd⟩)⟩) (by
    intro q hq
    rw [eq q hq]
    have big : (4:ℚ)≤q := by exact_mod_cast (hL q (mem_filter.mp hq).1).2.1
    exact ⟨div_pos (by linarith) (by linarith),le_rfl⟩) (by norm_num [B])
  have mprod : ∏ q ∈ M, (((q:ℚ)+1)/(q-1)) ≤ 145/100 := by
    rw [←prod_congr rfl eq]
    exact mm.trans (by norm_num [B])
  rw [←prod_filter_mul_prod_filter_not L pred]
  change (∏ q ∈ U, _)*(∏ q ∈ M, _) ≤ _
  rw [mul_comm]
  apply mul_le_mul mprod up _ (by norm_num)
  apply prod_nonneg
  intro q hq
  have big : (4:ℚ)≤q := by exact_mod_cast (hL q (mem_filter.mp hq).1).2.1
  exact div_nonneg (by linarith) (by linarith)

private theorem forest_sum (R L : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p ∧ p≠2)
    (hL : ∀ q ∈ L, Nat.Prime q ∧ 7≤q ∧ ∀ c, Nat.Prime c → c≠2 → c ∣ q+1 → c∈R)
    (budget : ∑ p ∈ R, (1:ℚ)/p ≤ 1/9) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ (145/100)*(4/3) := by
  have b := forest_sum_general R L hR (fun q hq => ⟨(hL q hq).1,by have := (hL q hq).2.1; omega,(hL q hq).2.2⟩) (1/9) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) budget
  exact b.trans (by norm_num)

theorem repeated_reciprocal_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    (1:ℚ)/9 < ∑ p ∈ repeatedOdd n, (1:ℚ)/p := by
  classical
  by_contra! budget
  let R := repeatedOdd n
  let O := n.primeFactors.erase 2
  let W (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  have rp p (hp : p∈R) : Nat.Prime p ∧ p≠2 ∧ 5≤p ∧ 2≤n.factorization p := by
    obtain ⟨pf,n2,rep⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have n3 : p≠3 := by rintro rfl; exact no3 (Nat.dvd_of_mem_primeFactors pf)
    have n4 : p≠4 := by rintro rfl; norm_num at pr
    exact ⟨pr,n2,by have := pr.two_le; omega,rep⟩
  have sp p (hp : p∈simple n) : Nat.Prime p ∧ 7≤p := by
    obtain ⟨ho,one⟩ := mem_filter.mp hp
    have pf := mem_of_mem_erase ho
    have pr := Nat.prime_of_mem_primeFactors pf
    have res := (branch_none hn (repeated_iff hn.2.ne') no3).2.2.1 p pf (ne_of_mem_erase ho) one
    have n4 : p≠4 := by rintro rfl; norm_num at pr
    exact ⟨pr,by have := pr.two_le; omega⟩
  obtain ⟨L,sub,closed,paths⟩ := forest hn
  have bound := forest_sum R L (fun p hp => ⟨(rp p hp).1,(rp p hp).2.1⟩)
    (fun q hq => ⟨(sp q (sub hq)).1,(sp q (sub hq)).2,closed q hq⟩) budget
  have simpleBound : ∏ p ∈ simple n, (1+W p) ≤ (145/100)*(4/3) := by
    have eq : ∏ p ∈ simple n, (1+W p) = ∏ p ∈ simple n, (1+1/(p:ℚ)) :=
      prod_congr rfl (fun p hp => by simp only [W,(mem_filter.mp hp).2,pow_one])
    exact eq ▸ paths.trans bound
  have repeatSum : ∑ p ∈ R, W p ≤ 1/45 := by
    have e : ∑ p ∈ R, W p ≤ ∑ p ∈ R, (1/5:ℚ)*(1/(p:ℚ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,_,big,rep⟩ := rp p hp
      have pq : (5:ℚ)≤p := by exact_mod_cast big
      have pw := pow_le_pow_right₀ (by linarith : (1:ℚ)≤p) rep
      have ge : (5:ℚ)*p ≤ (p:ℚ)^n.factorization p := by nlinarith [mul_le_mul_of_nonneg_right pq (by linarith : (0:ℚ)≤p)]
      dsimp [W]
      calc 1/(p:ℚ)^n.factorization p ≤ 1/(5*p) := one_div_le_one_div_of_le (by positivity) ge
           _ = _ := by ring
    rw [←Finset.mul_sum] at e
    change ∑ p ∈ R, (1:ℚ)/p ≤ 1/9 at budget
    linarith
  have repeatedBound := small_weights R W (fun p => by dsimp [W]; positivity) _ repeatSum (by norm_num)
  have a := lower_bound hn (repeated_iff hn.2.ne') no3
  rw [←fact2_eq] at a
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 1025/1024 := by
    have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 10≤n.factorization 2 by omega)
    norm_num at pw
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1024) pw]
  have partition : O.filter (fun p => ¬n.factorization p=1) = R := by
    ext p
    constructor
    · intro hp
      obtain ⟨ho,ne⟩ := mem_filter.mp hp
      have pf := mem_of_mem_erase ho
      have pos := fact_pos pf
      exact mem_filter.mpr ⟨pf, ne_of_mem_erase ho,by omega⟩
    · intro hp
      obtain ⟨pf,ne,rep⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,pf⟩,by omega⟩
  have weight := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ O,(1+W p))=2 at weight
  rw [←prod_filter_mul_prod_filter_not O (fun p => n.factorization p=1),partition] at weight
  change (1+1/(2:ℚ)^n.factorization 2)*((∏ p ∈ simple n,(1+W p))*(∏ p ∈ R,(1+W p)))=2 at weight
  have total := mul_le_mul bin (mul_le_mul simpleBound repeatedBound (by
    apply prod_nonneg; intro p _; dsimp [W]; positivity) (by norm_num)) (by
    dsimp [W]; positivity) (by norm_num)
  rw [weight] at total
  norm_num at total

#print axioms repeated_reciprocal_sum
end UnitaryResearch.HarmonicPressure
