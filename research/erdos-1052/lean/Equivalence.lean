import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The assigned implication is equivalent to finiteness of all unitary perfect numbers.
The arithmetic input proofs below are the accepted sibling-step files, with renamed declarations.
-/

namespace UnitaryResearch.Equivalence

namespace SiblingH1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2
-- Credit: @Lexovian

private lemma pow_mod_three_of_one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

theorem inputH1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, k, hk⟩
    have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    have hpe : p ^ e % 3 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, pow_mod_three_of_one _ _ hsq, hp]
    omega
  · rintro (hp | ⟨hp, k, hk⟩)
    · have hpe : p ^ e % 3 = 1 := pow_mod_three_of_one _ _ hp
      omega
    · have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
      have hpe : p ^ e % 3 = 1 := by
        rw [hk, ← two_mul, pow_mul]
        exact pow_mod_three_of_one _ _ hsq
      omega

end SiblingH1

namespace SiblingH2

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2
-- Credit: @Lexovian

private lemma pow_mod_three_of_one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma three_dvd_of_odd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, hk⟩ := he
  have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have hpe : p ^ e % 3 = 2 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, pow_mod_three_of_one _ _ hsq, hp]
  omega

theorem inputH2 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H2 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hdvd1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Finset.mem_filter] at hp
    exact three_dvd_of_odd p (e p) hp.2.1 hp.2.2
  have hdvd2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp (dvd_trans hdvd1 hdvd2)

end SiblingH2

theorem assigned_iff_finite :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 ↔
      {n | Erdos1052.IsUnitaryPerfect n}.Finite := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := h SiblingH1.inputH1 SiblingH2.inputH2
    refine ((Set.finite_Iic K).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
    intro n hn
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (hK n hn)) ⟨hn,rfl⟩
  · intro h _ _
    obtain ⟨F, hF⟩ := h.exists_finset
    refine ⟨F.sup (fun n : ℕ => n.primeFactors.card), fun n hn => ?_⟩
    exact Finset.le_sup (f := fun n : ℕ => n.primeFactors.card) ((hF n).mpr hn)

#print axioms assigned_iff_finite
end UnitaryResearch.Equivalence
