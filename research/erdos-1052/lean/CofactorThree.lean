import CofactorWindowTables
import CofactorTripleFinite
/-! Complete classification for at most three distinct primes in the odd cofactor. -/
namespace UnitaryResearch.CofactorThree
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorWindow
open UnitaryResearch.CofactorWindowBound UnitaryResearch.CofactorWindowPrefix UnitaryResearch.CofactorWindowTables
set_option maxHeartbeats 2300000
private theorem ordered {n : ℕ} (ct : (cof n).primeFactors.card=3) (h : 3∈(cof n).primeFactors) :
    ∃ u w,3<u ∧ u<w ∧ (cof n).primeFactors={3,u,w} := by
  let S:=(cof n).primeFactors
  have pair : (S.erase 3).card=2 := by have z:=card_erase_add_one h;change (S.erase 3).card+1=S.card at z;change S.card=3 at ct;omega
  obtain ⟨u,w,ne,e⟩:=card_eq_two.mp pair
  have both : S={3,u,w} := by rw [←e,insert_erase h]
  have low q (hq : q∈S.erase 3) : 3<q := by
    have :=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).two_le
    have :=ne_of_mem_erase hq
    have no : q≠2 := fun eq => (CofactorPairModel.oddcof n).not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hq))
    omega
  have lu:=low u (e ▸ mem_insert_self ..)
  have lw:=low w (e ▸ mem_insert_of_mem (mem_singleton_self w))
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨u,w,lu,l,both⟩
  · exact ⟨w,u,lw,l,by change S={3,w,u};rw [both,pair_comm u w]⟩

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : (cof n).primeFactors.card≤3) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  by_cases two' : (cof n).primeFactors.card≤2
  · exact CofactorTwo.classify hn two'
  have ct : (cof n).primeFactors.card=3 := by omega
  have so : (cof n).primeFactors⊆O n := fun p hp => CofactorPairModel.base hn hp
  have lim:=card_le_card so
  have size:=card_erase_add_one (two hn)
  change (O n).card+1=n.primeFactors.card at size
  by_cases nine : n.primeFactors.card≤9
  · exact Or.inr (Or.inr (Or.inr (OMA.Helpers.upq1052_main n hn (by omega) nine)))
  by_cases three : 3∣cof n
  · have m3:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,(positive n).ne'⟩
    obtain ⟨u,w,ug,uw,S⟩:=ordered ct m3
    have ca:=OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at ca
    have ag : 8≤n.factorization 2 := by omega
    have mu : u∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_self ..)
    have pr:=Nat.prime_of_mem_primeFactors mu
    have ex (p : ℕ) (hp : p∈(cof n).primeFactors) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase (so hp))
    have px p (hp : p∈(cof n).primeFactors) : p≤X n p := Nat.le_self_pow (by have :=ex p hp;omega : n.factorization p≠0) p
    have row {F : Finset ℕ} : ∀d∈den F,d∣(∏p∈F,p)^4 := fun d hd => (mem_filter.mp hd).2
    have small : u<29 := by
      by_contra! big
      have ll p (hp : p∈(cof n).primeFactors) (away : p∉({3}:Finset ℕ)) : 29≤p := by
        rw [S] at hp;simp only [mem_insert,mem_singleton] at hp away;omega
      have gg : gain n {3}≤ratio 3 := by simpa [gain] using ratio_le (by decide : 0<3) (px 3 m3)
      exact exclude hn ag ct (singleton_subset_iff.mpr m3) (by decide) ll row gg (first _ (mem_range.mpr (Nat.mod_lt _ (by decide))))
    have hu : u∈CofactorTripleFinite.us := by
      interval_cases u <;> first | decide +kernel | exact False.elim ((by decide +kernel : ¬ Nat.Prime _) pr)
    by_cases ws : w<181
    · exact (nine (CofactorTripleFinite.bound hn hu uw S ws)).elim
    have notsimple : ¬(n.factorization 3=1 ∧ n.factorization u=1) := fun e =>
      nine (CofactorTripleBudget.smallSimple hn ug uw S (by omega) e.1 e.2)
    have pairG : gain n {3,u}≤pairGain u := by
      rw [gain,prod_insert (by simp [show 3≠u by omega]),prod_singleton]
      have h3:=ex 3 m3
      have hU:=ex u mu
      by_cases lo : n.factorization 3=1
      · have e : 2≤n.factorization u := by by_contra! h;exact notsimple ⟨lo,by omega⟩
        apply le_trans _ (le_max_left ..)
        exact mul_le_mul (ratio_le (by decide) (px 3 m3)) (ratio_le (by positivity) (Nat.pow_le_pow_right (by omega : 0<u) e)) (by unfold ratio;positivity) (by unfold ratio;positivity)
      · apply le_trans _ (le_max_right ..)
        have e : 2≤n.factorization 3 := by omega
        exact mul_le_mul (ratio_le (by decide) (Nat.pow_le_pow_right (by decide : 0<3) e)) (ratio_le (by omega) (px u mu)) (by unfold ratio;positivity) (by unfold ratio;positivity)
    have check : cert {3,u} 181 (pairGain u) := by
      simp only [CofactorTripleFinite.us,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact second5 | exact second7 | exact second11 | exact second13 | exact second17 | exact second19 | exact second23
    have inc : ({3,u}:Finset ℕ)⊆(cof n).primeFactors := by simp [S]
    have big p (hp : p∈(cof n).primeFactors) (away : p∉({3,u}:Finset ℕ)) : 181≤p := by
      rw [S] at hp;simp only [mem_insert,mem_singleton] at hp away;omega
    exact (exclude hn ag ct inc (by decide) big row pairG (check _ (mem_range.mpr (Nat.mod_lt _ (by decide))))).elim
  · exact Or.inl (CofactorTernaryThree.iff.mp ⟨hn,three,cap⟩)
theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (cof n).primeFactors.card≤3) ↔ n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  constructor
  · rintro ⟨h,c⟩;exact classify h c
  · intro h;obtain ⟨p,c⟩:=CofactorTwo.iff.mpr h;exact ⟨p,by omega⟩
#print axioms iff
end UnitaryResearch.CofactorThree
