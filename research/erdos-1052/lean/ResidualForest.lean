import PrimeForest

/-! Remove selected small primes before constructing chains, keeping them as
possible divisors of terminal numerators. -/
namespace UnitaryResearch.ResidualForest
open Finset UnitaryResearch.PrimePowerBranch UnitaryResearch.PrimeForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 1000000
theorem pruned_forest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P K : Finset ℕ)
    (subset : P ⊆ simple n) (closed : ∀ p ∈ P, ∀ c ∈ simple n, c∉K → c∣p+1 → c∈P) :
    ∃ L ⊆ P, (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ repeatedOdd n ∪ K) ∧
    ∏ p ∈ P, (1+1/(p:ℚ)) ≤ ∏ p ∈ L, (((p:ℚ)+1)/(p-1)) := by
  classical
  let N := repeatedOdd n ∪ K
  have prime (q) (hq : q ∈ P) : q.Prime ∧ q≠2 ∧ n.factorization q=1 ∧ q ∈ n.primeFactors := by
    obtain ⟨hh,eq⟩ := mem_filter.mp (subset hq)
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hh),ne_of_mem_erase hh,eq,mem_of_mem_erase hh⟩
  obtain ⟨g,hg⟩ := exists_child N
  have divides (p) (hp : p ∈ P) : p+1 ∣ 2*n := by
    have h := UnitaryResearch.SieveConstraints.shifted_component_dvd hn (prime p hp).2.2.2
    simpa [(prime p hp).2.2.1,add_comm] using h
  have inP (p) (hp : p ∈ P) (ng : g p ≠ 1) : g p ∈ P := by
    obtain ⟨gp,g2,out⟩ := (hg p).2.2.1 ng
    have d := (gp.dvd_mul.mp ((hg p).1.trans (divides p hp))).resolve_left
      (fun hd => g2 ((Nat.prime_dvd_prime_iff_eq gp Nat.prime_two).mp hd))
    have mem := Nat.mem_primeFactors.mpr ⟨gp,d,hn.2.ne'⟩
    have pos := fact_pos mem
    apply closed p hp _ _ (fun mem => out (mem_union_right _ mem)) (hg p).1
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨g2,mem⟩,by
      by_contra ans
      exact out (mem_union_left _ (mem_filter.mpr ⟨mem,g2,by omega⟩))⟩
  have child (p) (hp : p ∈ P) (h : g p ∈ P) : 2*g p ≤ p+1 :=
    two_mul_le (prime _ h).1 (prime _ h).2.1 (prime _ hp).1 (prime _ hp).2.1 (hg p).1
  let L := P.filter (fun q => g q ∉ P)
  refine ⟨L,filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨hq,out⟩ := mem_filter.mp hq
    have one : g q=1 := by by_contra h; exact out (inP q hq h)
    exact (hg q).2.1 one
  · refine path_bound g (fun p : ℕ => ((p:ℚ)+1)/(p-1)) P.card P rfl
      (fun p hp => (prime p hp).1.pos) (fun p hp h => ?_) (fun p hp p' hp' h eq => ?_)
      (fun p hp => one_add_le_B (prime p hp).1.two_le)
      (fun p hp h => B_step (prime _ h).1.two_le (child p hp h))
    · have hh := child p hp h
      have gg := (prime _ h).1.two_le
      omega
    · by_contra ne
      have bound := UnitaryResearch.SieveConstraints.capacity hn (prime _ h).1 (prime _ h).2.1
      rw [(prime _ h).2.2.1] at bound
      have sub : ({p,p'} : Finset ℕ) ⊆ n.primeFactors.filter (fun r => n.factorization r=1 ∧ g p ∣ r+1) := by
        intro r hr
        rcases mem_insert.mp hr with he | hr
        · rw [he]
          exact mem_filter.mpr ⟨(prime p hp).2.2.2,(prime p hp).2.2.1,(hg p).1⟩
        · rw [mem_singleton.mp hr]
          exact mem_filter.mpr ⟨(prime p' hp').2.2.2,(prime p' hp').2.2.1,eq ▸ (hg p').1⟩
      have le := card_le_card sub
      rw [card_pair ne] at le
      omega


theorem after_prefix {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (A : Finset ℕ) :
    ∃ L ⊆ simple n \ A,
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈repeatedOdd n ∪ A) ∧
      ∏ p ∈ simple n \ A, (1+1/(p:ℚ)) ≤ ∏ p ∈ L, (((p:ℚ)+1)/(p-1)) :=
  pruned_forest hn _ A sdiff_subset (fun _ _ _ hc out _ => mem_sdiff.mpr ⟨hc,out⟩)

#print axioms after_prefix
end UnitaryResearch.ResidualForest
