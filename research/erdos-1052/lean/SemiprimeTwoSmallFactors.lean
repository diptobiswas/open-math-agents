import SemiprimeTwoEnvelope
import CofactorOneExceptionalShift
/-! Under two exceptions, a large exceptional base forces the exact
small components 3 and 5 and a second small exceptional prime. -/
namespace UnitaryResearch.SemiprimeTwoSmallFactors
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
set_option maxHeartbeats 1700000

theorem ranti {u x : ℕ} (up : 0<u) (lo : u≤x) : ratio x≤ratio u :=by
  unfold ratio;gcongr

theorem info {n p : ℕ} (hp : p∈others n) : 7≤p ∧ 1≤n.factorization p ∧ p≤X n p :=by
  obtain ⟨op,sm⟩:=mem_sdiff.mp hp
  have pf:=mem_of_mem_erase op
  have ne:=ne_of_mem_erase op
  have pp:=Nat.prime_of_mem_primeFactors pf
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two ne)
  have two:=pp.two_le
  simp only [mem_insert,mem_singleton,not_or] at sm
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
  exact ⟨by omega,ep,Nat.le_self_pow (by omega : n.factorization p≠0) p⟩

theorem badPair {n p t : ℕ} (two : (bad n).card≤2) (pm : p∈bad n) (pos : 0<t)
    (lo : ∀q∈(bad n).erase p,t≤X n q) : gain n (bad n)≤ratio (X n p)*ratio t :=by
  have ct:=card_erase_add_one pm
  have z:=prod_le_prod (s:=(bad n).erase p) (f:=fun q => ratio (X n q)) (g:=fun _ => ratio t)
    (fun q _ => by unfold ratio;positivity) (fun q hq => ranti pos (lo q hq))
  rw [prod_const] at z
  have one : 1≤ratio t :=by unfold ratio;linarith only [show (0:ℚ)≤1/(t:ℚ) by positivity]
  have d:=pow_le_pow_right₀ one (by omega : ((bad n).erase p).card≤1)
  rw [pow_one] at d
  unfold gain
  rw [←mul_prod_erase (bad n) (fun q => ratio (X n q)) pm]
  exact mul_le_mul_of_nonneg_left (z.trans d) (by unfold ratio;positivity)

def sm (n : ℕ) :=O n\others n

theorem smallCap {n u v : ℕ} (up : 0<u) (vp : 0<v)
    (three : 3∈sm n → u≤X n 3) (five : 5∈sm n → v≤X n 5) : gain n (sm n)≤ratio u*ratio v :=by
  let f (p : ℕ) :=if p=3 then ratio u else ratio v
  have sub : sm n⊆{3,5} :=by
    intro p hp;have h:=mem_sdiff.mp hp
    by_contra no;exact h.2 (mem_sdiff.mpr ⟨h.1,no⟩)
  have le:=prod_le_prod (s:=sm n) (f:=fun p => ratio (X n p)) (g:=f)
    (fun p _ => by unfold ratio;positivity) (by
      intro p hp;have cases:=sub hp;simp only [mem_insert,mem_singleton] at cases
      rcases cases with rfl|rfl
      · simpa only [f,if_pos rfl] using ranti up (three hp)
      · simpa only [f,if_neg (by decide : 5≠3)] using ranti vp (five hp))
  have full:=Finset.prod_le_prod_of_subset_of_one_le sub (f:=f)
    (fun p _ => by dsimp [f];split <;> unfold ratio <;> positivity)
    (fun p _ _ => by dsimp [f];split <;> unfold ratio <;> exact le_add_of_nonneg_right (by positivity))
  have value : (∏p∈({3,5}:Finset ℕ),f p)=ratio u*ratio v :=by simp [f]
  exact le.trans (full.trans value.le)

theorem powLow {n p : ℕ} (hp : p∈sm n) : p≤X n p :=
  Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase (mem_sdiff.mp hp).1);omega : n.factorization p≠0) p
theorem squareLow {n p : ℕ} (hp : p∈sm n) (ne : n.factorization p≠1) : p^2≤X n p :=by
  have pf:=mem_of_mem_erase (mem_sdiff.mp hp).1
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors pf).pos (by omega)

theorem mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) {S E : ℚ} (sn : 0≤S) (_bn : 0≤E)
    (sc : gain n (sm n)≤S) (bc : gain n (bad n)≤E) : 2≤(4097/4096)*S*(593/500)*E :=by
  have binary : 1+1/(2:ℚ)^n.factorization 2≤4097/4096 :=by
    have pw:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) high
    have lim:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) pw
    norm_num at lim;rw [one_div];linarith
  have g:=SemiprimeTwoEnvelope.envelope hn two
  have split : gain n (good n)*gain n (bad n)=gain n (others n) :=prod_sdiff (f:=fun p => ratio (X n p)) (show bad n⊆others n from filter_subset ..)
  have more : gain n (sm n)*gain n (others n)=gain n (O n) :=prod_sdiff (f:=fun p => ratio (X n p)) (show others n⊆O n from sdiff_subset)
  have eq : (1+1/(2:ℚ)^n.factorization 2)*gain n (O n)=2 :=by
    simpa only [gain,ratio,O,X,Nat.cast_pow] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have nn:=CofactorWindowBound.nonneg n
  have a:=mul_le_mul g bc (nn _) (by norm_num)
  have b:=mul_le_mul sc (split ▸ a) (nn _) sn
  have c:=mul_le_mul binary (more ▸ b) (nn _) (by norm_num)
  rw [eq] at c
  exact c.trans_eq (by ring)

theorem exact35 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) (pm : p∈bad n) (large : 19≤X n p) :
    n.factorization 3=1 ∧ n.factorization 5=1 :=by
  have bc:=badPair two pm (by decide : 0<7) (fun q h => by
    have v:=info (mem_filter.mp (mem_of_mem_erase h)).1;omega)
  have b:=bc.trans (mul_le_mul_of_nonneg_right (ranti (by decide : 0<19) large)
    (by unfold ratio;positivity))
  constructor
  · by_contra no
    have s:=smallCap (n:=n) (by decide : 0<9) (by decide : 0<5) (fun h => squareLow h no) (fun h => powLow h)
    have c:=mass hn two high (by unfold ratio;positivity) (by unfold ratio;positivity) s b
    norm_num [ratio] at c
  · by_contra no
    have s:=smallCap (n:=n) (by decide : 0<3) (by decide : 0<25) (fun h => powLow h) (fun h => squareLow h no)
    have c:=mass hn two high (by unfold ratio;positivity) (by unfold ratio;positivity) s b
    norm_num [ratio] at c

#print axioms exact35
end UnitaryResearch.SemiprimeTwoSmallFactors
