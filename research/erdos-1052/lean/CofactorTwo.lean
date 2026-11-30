import CofactorPartner
/-! Exact classification for at most two distinct cofactor primes. The
exponents of those primes and the binary exponent are unrestricted. -/
namespace UnitaryResearch.CofactorTwo
open Finset Nat UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.SplitModel
open UnitaryResearch.CofactorPairModel UnitaryResearch.CofactorPartner
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : (cof n).primeFactors.card≤2) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  by_cases any : (shared n).Nonempty
  · obtain ⟨p,ps⟩:=any
    have pf:=shared_mem ps
    have pb:=base hn pf
    have pp:=Nat.prime_of_mem_primeFactors pf
    have pn:=ne_of_mem_erase pb
    have pe:=twice hn ps
    obtain ⟨q,qf,qpne⟩:=other pb pe
    have qb:=base hn qf
    have qp:=Nat.prime_of_mem_primeFactors qf
    have qn:=ne_of_mem_erase qb
    have sub : ({p,q}:Finset ℕ)⊆(cof n).primeFactors := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro pf qf
    have pair : (cof n).primeFactors={p,q} := (eq_of_subset_of_card_le sub (by simpa only [card_pair qpne.symm] using cap)).symm
    have qlo := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase qb)
    have simpq : n.factorization q=1 := by
      by_contra no;exact CofactorParity.not_both hn pair qpne.symm pe (by omega)
    have sole : shared n={p} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ps)
      intro r hr
      have m:=shared_mem hr
      rw [pair,mem_insert,mem_singleton] at m
      apply mem_singleton.mpr
      exact m.resolve_right (fun eq => by have high := twice hn (eq ▸ hr);omega)
    obtain ⟨l⟩:=link hn pair qpne.symm pe
    have j1 : l.j=1 := by have := l.cap;have := l.pos;omega
    have eq:=l.eq
    rw [j1,pow_one] at eq
    obtain ⟨i,j,next⟩:=raw hn (pair.trans (pair_comm p q))
    rw [simpq,pow_one] at next
    rcases Nat.even_or_odd (n.factorization p) with even|odd
    · have i1:=CofactorParity.even_shift (j:=1) pp pn qp qn even (by simpa only [pow_one] using eq)
      rw [i1,pow_one] at eq
      have same:=even_base pp pn qp qn even (by omega) eq next
      subst p
      have e:=even_three pe eq next
      exact ThreeAnchor.classify hn (le_of_eq sole) (by omega)
    · have first:=OddPowerQuotient.shape (j:=1) pp pn qp qn odd pe (by simpa only [pow_one] using eq)
      rw [←first] at eq
      have same:=odd_base hn pair sole pp pn pe odd first eq
      subst p
      have e:=odd_three qp pe (by simpa only [show (3:ℕ)+1=4 by decide] using eq) next
      exact ThreeAnchor.classify hn (le_of_eq sole) (by omega)
  · have unique : Single n := by
      intro p hp u hu r pr r2 dp du
      by_contra ne
      exact any ⟨r,ConflictPairs.shared_of_pair hn hp hu ne pr r2 dp du⟩
    rcases ComponentClassification.classify hn unique with six|sixty|last
    · exact Or.inl six
    · exact Or.inr (Or.inl sixty)
    · exact Or.inr (Or.inr (Or.inr last))

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (cof n).primeFactors.card≤2) ↔ n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨hn,h⟩;exact classify hn h
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨(CofactorOne.iff.mpr (Or.inl rfl)).1,by decide +kernel⟩
    · exact ⟨(CofactorOne.iff.mpr (Or.inr rfl)).1,by decide +kernel⟩
    · exact ⟨(SharedFour.classify_four.mpr (Or.inr (Or.inr (Or.inl rfl)))).1,by decide +kernel⟩
    · exact ⟨(ComponentClassification.iff.mpr (Or.inr (Or.inr rfl))).1,by decide +kernel⟩
#print axioms iff
end UnitaryResearch.CofactorTwo
