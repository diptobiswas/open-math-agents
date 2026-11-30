import SemiprimeTwoSmallFactors

/-! Closed support sets and rational certificates for prescribed roots. -/
namespace UnitaryResearch.SemiprimeSmallRootCertificate
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.SemiprimeCoreWidth UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeTwoSmallFactors
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
open UnitaryResearch.CofactorOneExceptionalShift (Four)
set_option maxHeartbeats 1400000

def predecessor (q : ℕ) :=(2*q-1).minFac
def weak (q : ℕ) : Bool :=
  let x:=2*q-1
  let p:=predecessor q
  decide (p=x ∨ p^2∣x)
def expanded (R : Finset ℕ) : ℕ→Finset ℕ
  | 0 => {3,5}∪R
  | j+1 => let F:=expanded R j; F∪(F.filter (fun q => weak q)).image predecessor
def price (R : Finset ℕ) (p : ℕ) :=
  if 5<p ∧ p∉R ∧ ¬((1+p)/2).Prime then ratio (p^2) else ratio p

def Accept (R F : Finset ℕ) : Prop :=R⊆F ∧ 3∈F ∧ 5∈F ∧
  (∀q∈F,weak q=true → predecessor q∈F) ∧
  (F.card≤8 ∨ (4097/4096:ℚ)*(∏p∈F,price R p)<2)
instance (R F : Finset ℕ) : Decidable (Accept R F) :=by unfold Accept;infer_instance

theorem reduced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (R F : Finset ℕ)
    (roots : bad n⊆R) (rs : R⊆F) (three : 3∈F) (five : 5∈F)
    (closed : ∀q∈F,weak q=true → predecessor q∈F) : O n⊆F :=by
  let T:=others n\F
  have sends p (hp : p∈T) : Half n p∈T :=by
    obtain ⟨op,out⟩:=mem_sdiff.mp hp
    have gp : p∈good n :=mem_sdiff.mpr ⟨op,fun b => out (rs (roots b))⟩
    have qo:=(source hn gp).2.1
    refine mem_sdiff.mpr ⟨qo,fun hm => ?_⟩
    have po:=(mem_sdiff.mp op).1
    have pf:=mem_of_mem_erase po
    have xx : 2*Half n p-1=X n p :=by have :=(routing po).2;omega
    have pred : predecessor (Half n p)=p :=by unfold predecessor;rw [xx,value_min pf]
    have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
    have w : weak (Half n p)=true :=by
      unfold weak;apply decide_eq_true;rw [xx,pred]
      by_cases e : n.factorization p=1
      · left;simp [X,e]
      · right;exact pow_dvd_pow _ (by omega)
    exact out (pred ▸ closed _ hm w)
  have empty : T=∅ :=empty_of_stable sdiff_subset sends
  intro p po
  by_contra no
  have op : p∈others n :=mem_sdiff.mpr ⟨po,by simp only [mem_insert,mem_singleton,not_or];exact ⟨fun e => no (e ▸ three),fun e => no (e ▸ five)⟩⟩
  have hit : p∈T :=mem_sdiff.mpr ⟨op,no⟩
  rw [empty] at hit;exact Finset.notMem_empty _ hit

theorem priced {n : ℕ} (R F : Finset ℕ) (roots : bad n⊆R) (inc : O n⊆F) :
    gain n (O n)≤ ∏p∈F,price R p :=by
  have lim:=prod_le_prod (s:=O n) (f:=fun p => ratio (X n p)) (g:=price R)
    (fun p _ => by unfold ratio;positivity) (by
      intro p po
      have pf:=mem_of_mem_erase po
      have pp:=Nat.prime_of_mem_primeFactors pf
      have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
      unfold price
      split
      · rename_i h
        have op : p∈others n :=mem_sdiff.mpr ⟨po,by simp only [mem_insert,mem_singleton,not_or];omega⟩
        have different : n.factorization p≠1 :=by
          intro e
          have half : Half n p=(1+p)/2 :=by simp [Half,X,e]
          exact h.2.1 (roots (mem_filter.mpr ⟨op,fun pr => h.2.2 (half ▸ pr)⟩))
        exact ranti (pow_pos pp.pos _) (Nat.pow_le_pow_right pp.pos (by omega))
      · exact ranti pp.pos (Nat.le_self_pow (by omega : n.factorization p≠0) p))
  apply lim.trans (prod_le_prod_of_subset_of_one_le inc ?_ ?_)
  · intro p _;unfold price;split <;> unfold ratio <;> positivity
  · intro p _ _;unfold price;split <;> unfold ratio <;> exact le_add_of_nonneg_right (by positivity)

theorem check {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {R F : Finset ℕ}
    (roots : bad n⊆R) (ok : Accept R F) : Four n :=by
  obtain ⟨rs,three,five,closed,cert⟩:=ok
  have inc:=reduced hn R F roots rs three five closed
  rcases cert with size|sm
  · have ct:=card_le_card inc
    have eq:=card_erase_add_one (ComponentModel.two hn)
    change (O n).card+1=n.primeFactors.card at eq
    by_cases four : 4≤n.primeFactors.card
    · exact Or.inr (Or.inr (Or.inr (OMA.Helpers.upq1052_main n hn four (by omega))))
    · have co : (CofactorBalance.cof n).primeFactors⊆O n :=fun q hq => CofactorPairModel.base hn hq
      exact CofactorTwo.classify hn (by have :=card_le_card co;omega)
  · by_cases hi : 12≤n.factorization 2
    · exfalso
      have binary : 1+1/(2:ℚ)^n.factorization 2≤4097/4096 :=by
        have pw:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hi
        have lim:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) pw
        norm_num at lim;rw [one_div];linarith
      have cap:=mul_le_mul binary (priced R F roots inc) (CofactorWindowBound.nonneg n _) (by norm_num)
      have eq : (1+1/(2:ℚ)^n.factorization 2)*gain n (O n)=2 :=by
        simpa only [gain,ratio,O,X,Nat.cast_pow] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
      rw [eq] at cap;exact (not_lt_of_ge cap) sm
    · exact CofactorOneExceptionalShift.small hn (by omega)
#print axioms check
end UnitaryResearch.SemiprimeSmallRootCertificate
