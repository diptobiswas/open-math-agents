import SemiprimeOneEnvelope
import ResidualA01
import ResidualA02
import ResidualA03
import ResidualA04
import ResidualA05
import ResidualA06
import ResidualA07
import ResidualA08
import ResidualA09
import ResidualA10
import ResidualA11
/-! With at most one exceptional shifted half among bases above 5,
the only unitary perfect numbers are the first four known examples. -/
namespace UnitaryResearch.CofactorOneExceptionalShift
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
open UnitaryResearch.UnrestrictedBinary
set_option maxHeartbeats 1600000
def Four (n : ℕ) := n=6 ∨ n=60 ∨ n=90 ∨ n=87360
theorem small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : n.factorization 2<12) : Four n :=by
  have pos:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two hn)
  let a:=n.factorization 2
  have eq : n.factorization 2=a :=rfl
  change a<12 at h;change 1 ≤ a at pos
  interval_cases a
  · rcases a1 hn eq with v|v;exact Or.inl v;exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inl (a2 hn eq))
  · exact (a3 hn eq).elim
  · exact (a4 hn eq).elim
  · exact (a5 hn eq).elim
  · exact Or.inr (Or.inr (Or.inr (a6 hn eq)))
  · exact (a7 hn eq).elim
  · exact (a8 hn eq).elim
  · exact (a9 hn eq).elim
  · exact (a10 hn eq).elim
  · exact (a11 hn eq).elim
theorem small_primes {n : ℕ} : gain n (O n\others n) ≤ 8/5 :=by
  let U:=O n\others n
  have sub : U⊆{3,5} :=by
    intro p hp
    by_contra no
    have h:=mem_sdiff.mp hp
    exact h.2 (mem_sdiff.mpr ⟨h.1,no⟩)
  have exactGain : gain n U ≤ ∏p∈U,ratio p :=by
    apply prod_le_prod
    · intro p hp;unfold ratio;positivity
    · intro p hp
      have op:=(mem_sdiff.mp hp).1
      have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
      have le:=Nat.le_self_pow (by omega : n.factorization p≠0) p
      have pp:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase op)).pos
      unfold ratio X;gcongr
  have all:=Finset.prod_le_prod_of_subset_of_one_le sub (f:=ratio) (fun p _ => by unfold ratio;positivity) (fun p _ _ => by unfold ratio;linarith only [show (0:ℚ) ≤ 1/(p:ℚ) by positivity])
  have r : (∏p∈({3,5}:Finset ℕ),ratio p)=8/5 :=by norm_num [ratio]
  exact exactGain.trans (all.trans r.le)
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (one : (bad n).card ≤ 1) : Four n :=by
  by_cases low : n.factorization 2<12
  · exact small hn low
  by_cases cap : Cap n 17
  · exact SemiprimeSupportCertificate.seventeen hn cap
  exfalso
  unfold Cap at cap
  push Not at cap
  obtain ⟨p,po,pg,fail⟩:=cap
  have pm : p∈bad n :=mem_filter.mpr ⟨po,fail⟩
  have set : bad n={p} :=by
    ext q
    simp only [mem_singleton]
    exact ⟨fun h => Finset.card_le_one.mp one q h p pm,fun e => e ▸ pm⟩
  have op:=(mem_sdiff.mp po).1
  have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase op)
  have odd:=Nat.odd_iff.mp (pr.odd_of_ne_two (ne_of_mem_erase op))
  have e:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
  have ge : 19 ≤ X n p :=(show 19 ≤ p by omega).trans (Nat.le_self_pow (by omega : n.factorization p≠0) p)
  have sing : gain n (bad n) ≤ 20/19 :=by
    simp only [set,gain,prod_singleton,ratio]
    have :=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<19) (by exact_mod_cast ge : (19:ℚ) ≤ X n p)
    linarith
  have oddGain:=SemiprimeOneEnvelope.envelope hn one
  have split : gain n (good n)*gain n (bad n)=gain n (others n) :=prod_sdiff (f:=fun p => ratio (X n p)) (show bad n⊆others n from filter_subset ..)
  have more : gain n (O n\others n)*gain n (others n)=gain n (O n) :=prod_sdiff (f:=fun p => ratio (X n p)) (show others n⊆O n from sdiff_subset)
  have base : (1+1/(2:ℚ)^n.factorization 2)*gain n (O n)=2 :=by
    simpa only [gain,ratio,O,X,Nat.cast_pow] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have binary : 1+1/(2:ℚ)^n.factorization 2 ≤ 4097/4096 :=by
    have pw:=pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 12 ≤ n.factorization 2 by omega)
    have lim:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) pw
    norm_num at lim;rw [one_div];linarith
  have nn:=CofactorWindowBound.nonneg n
  have first:=mul_le_mul oddGain sing (nn _) (by norm_num)
  rw [split] at first
  have second:=mul_le_mul (small_primes (n:=n)) first (nn _) (by norm_num)
  rw [more] at second
  have final:=mul_le_mul binary second (nn _) (by norm_num)
  rw [base] at final;norm_num at final
theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (bad n).card ≤ 1) ↔ Four n :=by
  constructor
  · rintro ⟨hn,one⟩;exact classify hn one
  · intro four
    have hn:=(CofactorTwo.iff.mpr four).1
    refine ⟨hn,?_⟩
    rcases four with rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms iff
#print axioms classify
end UnitaryResearch.CofactorOneExceptionalShift
