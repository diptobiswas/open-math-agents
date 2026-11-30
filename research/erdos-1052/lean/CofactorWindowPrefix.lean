import CofactorWindowBound
/-! Use a known set F of cofactor primes and a lower bound for every
remaining prime. All dependence on the large primes is monotone. -/
namespace UnitaryResearch.CofactorWindowPrefix
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorWindow UnitaryResearch.CofactorWindowBound UnitaryResearch.CofactorEuler
set_option maxHeartbeats 2000000
def Fprod (F : Finset ℕ) := ∏q∈F,factor q
def testN (N : ℕ) (B F : Finset ℕ) (L r : ℕ) (g : ℚ) : Prop :=
  (257/256:ℚ)*(g*ratio L^(N-F.card))*(∏x∈window B F r,ratio x) <
  2*(1-(3/4:ℚ)*(Fprod F*factor L^(N-F.card)-∑d∈B,weight d))
instance (N : ℕ) (B F : Finset ℕ) (L r : ℕ) (g : ℚ) : Decidable (testN N B F L r g) := inferInstanceAs (Decidable (_<_))
abbrev test := testN 3
theorem ratio_le {p q : ℕ} (hp : 0<p) (le : p≤q) : ratio q≤ratio p := by
  unfold ratio;apply add_le_add_right;exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast le)
theorem excludeN {n L N : ℕ} {F B : Finset ℕ} {g : ℚ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ag : 8≤n.factorization 2) (ct : (cof n).primeFactors.card=N) (inc : F⊆(cof n).primeFactors)
    (Lg : 2≤L) (large : ∀p∈(cof n).primeFactors,p∉F → L≤p) (bd : ∀d∈B,d∣(∏p∈F,p)^4)
    (localG : gain n F≤g) (check : testN N B F L (n.factorization 2%120) g) : False := by
  let S:=(cof n).primeFactors
  let U:=S\F
  have card' : U.card=N-F.card := by have :=card_sdiff_add_card_eq_card inc;change U.card+F.card=S.card at this;change S.card=N at ct;omega
  have fpos p (hp : p∈S) : 0≤factor p := by
    have pp:=Nat.prime_of_mem_primeFactors hp
    unfold factor;apply div_nonneg (by positivity);exact sub_nonneg.mpr (by exact_mod_cast pp.one_lt.le)
  have eu : (∏p∈U,factor p)≤factor L^(N-F.card) := by
    rw [←card',←prod_const]
    apply prod_le_prod (fun p hp => fpos p (mem_sdiff.mp hp).1)
    intro p hp;exact decreasing Lg (large p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have ra : gain n U≤ratio L^(N-F.card) := by
    rw [←card',←prod_const]
    apply prod_le_prod (fun p _ => by unfold ratio;positivity)
    intro p hp
    have ps:=(mem_sdiff.mp hp).1
    have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase (CofactorPairModel.base hn ps))
    exact ratio_le (by omega) ((large p ps (mem_sdiff.mp hp).2).trans (Nat.le_self_pow (by omega : n.factorization p≠0) p))
  have epos : 0≤Fprod F := prod_nonneg fun p hp => fpos p (inc hp)
  have fsplit : (∏p∈U,factor p)*Fprod F=∏p∈S,factor p :=prod_sdiff inc
  have gsplit : gain n U*gain n F=gain n S := prod_sdiff (f:=fun p => ratio (X n p)) inc
  have ee:=mul_le_mul_of_nonneg_right eu epos
  rw [fsplit,mul_comm] at ee
  have gg:=mul_le_mul ra localG (nonneg n F) (by unfold ratio;positivity)
  rw [gsplit,mul_comm] at gg
  have win : 0≤∏x∈window B F (n.factorization 2%120),ratio x := prod_nonneg (fun x _ => by unfold ratio;positivity)
  have gm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gg (by norm_num : 0≤(257/256:ℚ))) win
  have env:=bound hn ag inc bd
  unfold testN at check
  change _≤(257/256:ℚ)*gain n S*_ at env
  linarith only [ee,gm,env,check]
theorem exclude {n L : ℕ} {F B : Finset ℕ} {g : ℚ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ag : 8≤n.factorization 2) (ct : (cof n).primeFactors.card=3) (inc : F⊆(cof n).primeFactors)
    (Lg : 2≤L) (large : ∀p∈(cof n).primeFactors,p∉F → L≤p) (bd : ∀d∈B,d∣(∏p∈F,p)^4)
    (localG : gain n F≤g) (check : test B F L (n.factorization 2%120) g) : False := excludeN hn ag ct inc Lg large bd localG check
#print axioms exclude
end UnitaryResearch.CofactorWindowPrefix
