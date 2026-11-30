import SparseState

/-! Positive small binary exponents: force the small prime factors of numerator
components, and reject any request for a second copy of a simple odd prime. -/
namespace UnitaryResearch.SmallBinary
open Finset UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch UnitaryResearch.SparseState
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 1000000

def Thin (n : ℕ) := Erdos1052.IsUnitaryPerfect n ∧ ∑ p ∈ repeatedOdd n, (1:ℚ)/p ≤ sigma

theorem two_base {n : ℕ} (h : Thin n) : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
  ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h.1,h.1.2.ne'⟩

theorem small_simple {n p : ℕ} (h : Thin n) (low : p≤cutoff) (ne : p≠2) (mem : p∈n.primeFactors) : p∈simple n := by
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem⟩,?_⟩
  have pos := fact_pos mem
  by_contra diff
  have rep : p∈repeatedOdd n := mem_filter.mpr ⟨mem,ne,by omega⟩
  have pr := Nat.prime_of_mem_primeFactors mem
  have pq : (0:ℚ)<p := by exact_mod_cast pr.pos
  have lower := single_le_sum (f:=fun q : ℕ => (1:ℚ)/q) (fun _ _ => by positivity) rep
  have e := (div_le_iff₀ pq).mp (lower.trans h.2)
  dsimp [sigma] at e
  have small : (p:ℚ)≤10^12 := by exact_mod_cast low
  linarith

theorem forced {n u p : ℕ} (h : Thin n) (pm : p.Prime) (ne : p≠2) (low : p≤cutoff)
    (mem : u∈n.primeFactors) (edge : p∣1+u^n.factorization u) : p∈simple n := by
  have div := edge.trans (UnitaryResearch.SieveConstraints.shifted_component_dvd h.1 mem)
  have dn := (pm.dvd_mul.mp div).resolve_left (fun d => ne ((Nat.prime_dvd_prime_iff_eq pm Nat.prime_two).mp d))
  exact small_simple h low ne (Nat.mem_primeFactors.mpr ⟨pm,dn,h.1.2.ne'⟩)

theorem seed {n p a : ℕ} (h : Thin n) (ha : n.factorization 2=a) (pr : p.Prime)
    (ne : p≠2) (low : p≤cutoff) (edge : p∣1+2^a) : p∈simple n :=
  forced h pr ne low (two_base h) (ha ▸ edge)

theorem follows {n p q : ℕ} (h : Thin n) (mem : p∈simple n) (pr : q.Prime)
    (ne : q≠2) (low : q≤cutoff) (edge : q∣1+p) : q∈simple n := by
  obtain ⟨ho,one⟩ := mem_filter.mp mem
  apply forced h pr ne low (mem_of_mem_erase ho)
  simpa only [one,pow_one] using edge

theorem norm_at {n p : ℕ} (mem : p∈simple n) : n.factorization p=1 := (mem_filter.mp mem).2

theorem base_at {n p : ℕ} (mem : p∈simple n) : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp mem).1

theorem cannot_square {n r : ℕ} (h : Thin n) (mem : r∈simple n) (d : r^2∣2*n) : False := by
  have rm := base_at mem
  have rp := Nat.prime_of_mem_primeFactors rm
  have ne := ne_of_mem_erase (mem_filter.mp mem).1
  have r2 : ¬r∣2 := fun div => ne ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp div)
  have count := (rp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ)≠0) h.1.2.ne')).mp d
  rw [Nat.factorization_mul (by decide) h.1.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd r2, zero_add,norm_at mem] at count
  omega

theorem double {n r u : ℕ} (h : Thin n) (mem : r∈simple n) (src : u∈n.primeFactors)
    (d : r^2∣1+u^n.factorization u) : False :=
  cannot_square h mem (d.trans (UnitaryResearch.SieveConstraints.shifted_component_dvd h.1 src))

theorem reused {n r u v : ℕ} (h : Thin n) (mem : r∈simple n) (uS : u∈n.primeFactors)
    (vS : v∈n.primeFactors) (ne : u≠v) (du : r∣1+u^n.factorization u) (dv : r∣1+v^n.factorization v) : False := by
  have sub : ({u,v}:Finset ℕ)⊆n.primeFactors := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro uS vS
  have mul := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair ne,UnitaryResearch.unitary_product h.1] at mul
  apply cannot_square h mem
  simpa only [pow_two] using (mul_dvd_mul du dv).trans mul

theorem exact_number_of_perfect {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a) (A : Finset ℕ)
    (sub : A⊆simple n) (done : (1+1/(2:ℚ)^a)*abund A=2) :
    n=2^a*(∏ p ∈ A,p) := by
  classical
  let O := n.primeFactors.erase 2
  let W (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have os : A⊆O := fun p hp => (mem_filter.mp (sub hp)).1
  have weights : ∏ p ∈ A, W p = abund A := prod_congr rfl (fun p hp => by
    simp only [W,norm_at (sub hp),pow_one])
  have total := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ O,W p)=2 at total
  rw [ha,←Finset.prod_sdiff os,weights,mul_left_comm,done] at total
  have exact_set : A=O := by
    apply Finset.Subset.antisymm os
    intro p hp
    by_contra out
    have pm : p∈O \ A := mem_sdiff.mpr ⟨hp,out⟩
    have big (q) (hq : q∈O \ A) : 1<W q := by
      have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hq).1)
      have qp : (0:ℚ)<q := by exact_mod_cast pr.pos
      dsimp [W]; linarith [show (0:ℚ)<1/(q:ℚ)^n.factorization q by positivity]
    have up : W p ≤ ∏ q ∈ O \ A,W q := by
      have le := prod_le_prod_of_subset_of_one_le (f:=W) (Finset.singleton_subset_iff.mpr pm)
        (fun q hq => by dsimp [W]; positivity) (fun q hq _ => (big q hq).le)
      simpa only [prod_singleton] using le
    linarith [big p pm]
  have eq := prod_primeFactors_pow_self hn.2.ne'
  rw [←mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩),ha] at eq
  change 2^a*(∏ p ∈ O,p^n.factorization p)=n at eq
  rw [←exact_set] at eq
  have exp : (∏ p ∈ A,p^n.factorization p)=∏ p ∈ A,p :=
    prod_congr rfl (fun p hp => by rw [norm_at (sub hp),pow_one])
  rwa [exp,eq_comm] at eq

theorem exact_number {n a : ℕ} (h : Thin n) (ha : n.factorization 2=a) (A : Finset ℕ)
    (sub : A⊆simple n) (done : (1+1/(2:ℚ)^a)*abund A=2) :
    n=2^a*(∏ p ∈ A,p) :=
  exact_number_of_perfect h.1 ha A sub done

#print axioms reused
#print axioms exact_number
end UnitaryResearch.SmallBinary
