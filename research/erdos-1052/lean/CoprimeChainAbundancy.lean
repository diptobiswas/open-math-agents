import ComponentModel
import CofactorThree
import OddNine
/-! Exact classification of a single divisibility chain, with no condition
on its positive integer quotients. An arbitrary such subchain of the odd
components has abundancy strictly less than 16/9. -/
namespace UnitaryResearch.CoprimeChainAbundancy
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.SparseKernel
open UnitaryResearch.SparseState (abund)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti B_step)
set_option maxHeartbeats 1800000
def gain (L : List ℕ) : ℚ := (L.map (fun x : ℕ => 1+1/(x:ℚ))).prod
def Rel (x y : ℕ) := x∣y+1
instance (x y : ℕ) : Decidable (Rel x y) := inferInstanceAs (Decidable (x∣y+1))
theorem weightBound {n x : ℕ} {L : List ℕ} (sub : ∀t∈x::L,t∈P n)
    (ch : (x::L).IsChain Rel) : gain (x::L)<weight x :=by
  induction L generalizing x with
  | nil =>
    have xg:=(component (sub x (by simp))).2.2
    have xq : (3:ℚ)≤x :=by exact_mod_cast xg
    change (1+1/(x:ℚ))*1<((x:ℚ)+1)/(x-1)
    rw [mul_one]
    field_simp [show (0:ℚ)<x by linarith,show (0:ℚ)<x-1 by linarith]
    nlinarith
  | cons y ys ih =>
    have h:=List.isChain_cons_cons.mp ch
    have px:=component (sub x (by simp))
    have py:=component (sub y (by simp))
    obtain ⟨k,hk⟩:=h.1
    have kg : 2≤k :=by
      by_contra! lo
      interval_cases k
      · simp at hk
      · rw [mul_one] at hk
        have ox:=Nat.odd_iff.mp px.1;have oy:=Nat.odd_iff.mp py.1
        omega
    have step:=B_step (c:=x) (p:=y) (by have :=px.2.2;omega)
      (show 2*x≤y+1 by have :=Nat.mul_le_mul_left x kg;omega)
    have tail:=ih (fun t ht => sub t (List.mem_cons_of_mem _ ht)) h.2
    exact (mul_lt_mul_of_pos_left tail (by positivity : (0:ℚ)<1+1/(x:ℚ))).trans_le step
theorem envelope {n : ℕ} (L : List ℕ) (sub : ∀t∈L,t∈P n) (ch : L.IsChain Rel) :
    gain L<16/9 :=by
  cases L with
  | nil => norm_num [gain]
  | cons x xs =>
    have px:=component (sub x (by simp))
    by_cases x3 : x=3
    · subst x
      cases xs with
      | nil => norm_num [gain]
      | cons y ys =>
        have h:=List.isChain_cons_cons.mp ch
        have py:=component (sub y (by simp))
        have dy : 3∣y+1:=h.1
        have sy:=fun t (ht : t∈y::ys) => sub t (List.mem_cons_of_mem _ ht)
        by_cases y5 : y=5
        · subst y
          cases ys with
          | nil => norm_num [gain]
          | cons z zs =>
            have h':=List.isChain_cons_cons.mp h.2
            have pz:=component (sub z (by simp))
            have dz : 5∣z+1 := h'.1
            have z9 : z≠9 :=by
              intro eq;subst z
              exact (by decide : ¬(3:ℕ).Coprime 9) (coprime (sub 3 (by simp)) (sub 9 (by simp)) (by decide))
            have zg : 19≤z :=by
              have oz:=Nat.odd_iff.mp pz.1
              have :=pz.2.2
              omega
            have tail:=(weightBound (fun t ht => sy t (List.mem_cons_of_mem _ ht)) h'.2).trans_le
              (B_anti (a:=19) (by decide) zg)
            change gain (z::zs)<((19:ℚ)+1)/(19-1) at tail
            change (1+1/(3:ℚ))*((1+1/(5:ℚ))*gain (z::zs))<_
            linarith
        · have yg : 11≤y :=by
            have oy:=Nat.odd_iff.mp py.1
            have :=py.2.2
            omega
          have tail:=(weightBound sy h.2).trans_le (B_anti (a:=11) (by decide) yg)
          change gain (y::ys)<((11:ℚ)+1)/(11-1) at tail
          change (1+1/(3:ℚ))*gain (y::ys)<_
          linarith
    · have xg : 5≤x :=by have :=px.2.2;have :=Nat.odd_iff.mp px.1;omega
      exact ((weightBound sub ch).trans_le (B_anti (a:=5) (by decide) xg)).trans
        (by norm_num [weight])
theorem packed {n : ℕ} {S : Finset ℕ} (sub : S⊆P n) (ch : (S.sort (·≤·)).IsChain Rel) :
    abund S<16/9 :=by
  have eq : gain (S.sort (·≤·))=abund S :=by
    unfold gain abund
    change _=(S.val.map (fun x : ℕ => 1+1/(x:ℚ))).prod
    rw [←S.sort_eq (·≤·)];rfl
  rw [←eq];exact envelope _ (fun _ ht => sub ((mem_sort _).mp ht)) ch
theorem outside {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (sub : S⊆P n)
    (ch : (S.sort (·≤·)).IsChain Rel) :
    9/8 < (1+1/(2:ℚ)^n.factorization 2)*abund (P n\S) :=by
  have b:=balance hn
  have split : abund (P n\S)*abund S=abund (P n) :=prod_sdiff sub
  rw [←split,←mul_assoc] at b
  let k:ℚ:=(1+1/(2:ℚ)^n.factorization 2)*abund (P n\S)
  have kp : 0<k :=by dsimp [k,abund];positivity
  have up:=mul_lt_mul_of_pos_left (packed sub ch) kp
  change k*abund S=2 at b
  change 9/8<k
  linarith only [up,b]
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ch : ((P n).sort (·≤·)).IsChain Rel) :
    n=6 ∨ n=60 ∨ n=90 :=by
  have lg:=outside hn (Subset.rfl (s:=P n)) ch
  simp [abund] at lg
  have hi : n.factorization 2≤2 :=by
    by_contra! h
    have big:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 3≤n.factorization 2 by omega)
    have e:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^3) big
    norm_num only [one_div,Nat.reducePow] at e lg
    linarith
  have ct:=OddNine.count hn
  have inc : (CofactorBalance.cof n).primeFactors⊆O n := fun _ hp => CofactorPairModel.base hn hp
  rcases CofactorThree.classify hn (by have :=card_le_card inc;omega) with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · subst n;exact ((by decide +kernel : ¬(87360:ℕ).factorization 2≤2) hi).elim
theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ ((P n).sort (·≤·)).IsChain Rel) ↔ n=6 ∨ n=60 ∨ n=90 :=by
  constructor
  · rintro ⟨h,c⟩;exact classify h c
  · rintro (rfl|rfl|rfl)
    · exact ⟨(CofactorTwo.iff.mpr (Or.inl rfl)).1,by decide +kernel⟩
    · exact ⟨(CofactorTwo.iff.mpr (Or.inr (Or.inl rfl))).1,by
        rw [show P 60={3,5} by decide +kernel,Finset.sort_insert (s:={5}) (a:=3) (r:=(·≤·)) (by simp) (by decide),Finset.sort_singleton]
        decide +kernel⟩
    · exact ⟨(CofactorTwo.iff.mpr (Or.inr (Or.inr (Or.inl rfl)))).1,by
        rw [show P 90={5,9} by decide +kernel,Finset.sort_insert (s:={9}) (a:=5) (r:=(·≤·)) (by simp) (by decide),Finset.sort_singleton]
        decide +kernel⟩
#print axioms iff
#print axioms outside
end UnitaryResearch.CoprimeChainAbundancy
