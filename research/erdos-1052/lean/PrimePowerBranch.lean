import BinaryLayers
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

/-! A finite family with no a priori bound on the size of any of the repeated primes.
The two imported ingredients outside this workspace are the project's sparse-prime
extension of Graham's estimate and its numerical sufficient condition for sparseness.
-/
namespace UnitaryResearch.PrimePowerBranch
open Nat Finset UnitaryResearch.BinaryLayers

def repeatedOdd (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)

/-- Each layer in l^k occupies a different repeated odd prime strictly above l. -/
theorem large_repeated {n l k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (pl : l.Prime) (large : 5 ≤ l) (lm : l % 3 = 2)
    (ha : n.factorization 2 = l ^ k) :
    k ≤ ((repeatedOdd n).filter (fun q => l < q)).card := by
  classical
  let S := (repeatedOdd n).filter (fun q => l < q)
  have lo : Odd l := pl.odd_of_ne_two (by omega)
  have odd : Odd (n.factorization 2) := ha ▸ lo.pow
  have binary : 2 ^ (n.factorization 2) + 1 ∣ 2 * n := by
    rw [← UnitaryResearch.unitary_product hn, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem odd)
  have supply (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      ∃ q ∈ S, orderOf (-(2 : ZMod q)) = l ^ j := by
    obtain ⟨jp,jk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨q,pq,big,res,div,ord⟩ := primitive_layer pl lo large lm jp
    have powdiv : l^j ∣ n.factorization 2 := ha ▸ pow_dvd_pow l jk
    have qdvd := (pq.dvd_mul.mp ((seed_lift odd powdiv div).trans binary)).resolve_left (by
      intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    have mem := Nat.mem_primeFactors.mpr ⟨pq,qdvd,hn.2.ne'⟩
    have even := even_of_binary_uses_three hn odd hthree mem (by omega) res
    have pos := pq.factorization_pos_of_dvd hn.2.ne' qdvd
    let : Fact q.Prime := ⟨pq⟩
    have nz : -(2 : ZMod q) ≠ 0 := by
      rw [neg_ne_zero]
      intro hz
      have d := (ZMod.natCast_eq_zero_iff 2 q).mp hz
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    have dvd := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at dvd
    have le := Nat.le_of_dvd (show 0 < q-1 by omega) dvd
    have ll : l ≤ l^j := Nat.le_pow (by omega)
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,by omega,?_⟩,by omega⟩,ord⟩
    obtain ⟨u,hu⟩ := even
    omega
  let q (j : ℕ) := if h : j ∈ Finset.Icc 1 k then Classical.choose (supply j h) else 0
  have spec (j) (hj : j ∈ Finset.Icc 1 k) : q j ∈ S ∧ orderOf (-(2 : ZMod (q j))) = l^j := by
    have same : q j = Classical.choose (supply j hj) := by simp only [q,dif_pos hj]
    rw [same]
    exact Classical.choose_spec (supply j hj)
  have inj : Set.InjOn q (Finset.Icc 1 k) := by
    intro i hi j hj eq
    have a := (spec i hi).2
    rw [eq,(spec j hj).2] at a
    exact ((pow_right_injective₀ pl.pos pl.ne_one) a).symm
  have c := Finset.card_le_card_of_injOn q (fun j hj => (spec j hj).1) inj
  simpa [Nat.card_Icc] using c

/-- If the number of repeated odd primes is at most k, the base of the binary
exponent l^k is bounded explicitly even when every odd prime and exponent is unrestricted. -/
theorem bound_prime_base {n l k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (pl : l.Prime) (large : 5 ≤ l) (lm : l % 3 = 2)
    (hk : 2 ≤ k) (ha : n.factorization 2 = l ^ k) (hcard : (repeatedOdd n).card ≤ k) :
    l ≤ 526*k*(k+3) := by
  let S := repeatedOdd n
  have force := large_repeated hn hthree pl large lm ha
  have sub : S.filter (fun q => l < q) ⊆ S := Finset.filter_subset _ _
  have eq : S.filter (fun q => l < q) = S :=
    Finset.eq_of_subset_of_card_le sub (hcard.trans force)
  have card : S.card = k := le_antisymm hcard (force.trans (Finset.card_le_card sub))
  have bigger (q) (hq : q ∈ S) : l < q := by
    have hf : q ∈ S.filter (fun q => l < q) := by rw [eq]; exact hq
    exact (Finset.mem_filter.mp hf).2
  by_contra! high
  have adm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.admissible_of_large_members S
    (card ▸ hk) (fun q hq => by rw [card]; exact high.trans (bigger q hq))
  have hPrime (q) (hq : q ∈ S) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_adic_le_nine_of_sparse_nonsimple
    hn (fun q hq => ⟨hPrime q hq,adm.1 q hq⟩) adm.2 (by
      intro q hq nq out
      have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
      by_contra h
      exact out (Finset.mem_filter.mpr ⟨hq,nq,by omega⟩)) (by
      intro four
      rw [← Nat.factorization_def _ Nat.prime_two, ha] at four
      have odd : Odd (l ^ k) := (pl.odd_of_ne_two (by omega)).pow
      exact False.elim (odd.not_two_dvd_nat (dvd_trans (by decide : 2 ∣ 4) four)))
  rw [← Nat.factorization_def _ Nat.prime_two,ha] at bound
  have small := Nat.pow_le_pow_right (by omega : 0 < l) hk
  rw [pow_two] at small
  nlinarith

theorem finite_prime_power_branch (k : ℕ) (hk : 2 ≤ k) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 3 = 1 ∧
      (repeatedOdd n).card ≤ k ∧
      ∃ l : ℕ, l.Prime ∧ 5 ≤ l ∧ l % 3 = 2 ∧ n.factorization 2 = l ^ k}.Finite := by
  let K := (526*k*(k+3)) ^ k + 2
  refine ((Set.finite_Iic K).biUnion fun j _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors j).subset ?_
  rintro n ⟨hn,three,rep,⟨l,pl,large,lm,ha⟩⟩
  have limit := bound_prime_base hn three pl large lm hk ha rep
  have power := Nat.pow_le_pow_left limit k
  have cnt := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [← Nat.factorization_def _ Nat.prime_two,ha] at cnt
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (by dsimp [K]; omega)) ⟨hn,rfl⟩

#print axioms bound_prime_base
#print axioms finite_prime_power_branch
end UnitaryResearch.PrimePowerBranch
