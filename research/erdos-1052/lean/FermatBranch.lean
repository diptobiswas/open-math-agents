import BinaryLayers
import Mathlib.NumberTheory.Fermat

/-! A complementary restriction when three does not divide a unitary perfect number. -/
namespace UnitaryResearch.FermatBranch
open Nat OMA.R_Erdos1052_erdos_1052_R1

/-- A prime of residue 2 modulo 3 in the t-th Fermat number must occur to even
exponent in n, and its predecessor absorbs a prescribed power of 2. -/
theorem fermat_witness {n t m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (three_free : ¬ 3 ∣ n) (tpos : 0 < t) (mo : Odd m)
    (binary : n.factorization 2 = 2 ^ t * m) :
    ∃ q ∈ n.primeFactors, 5 ≤ q ∧ q % 3 = 2 ∧ Even (n.factorization q) ∧
      2 ^ (t + 1) ∣ q - 1 ∧ (1 < t → 2 ^ (t + 2) ∣ q - 1) := by
  have ft : fermatNumber t % 3 = 2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tpos.ne'
    rw [fermatNumber, pow_succ' 2 j, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨q,qp,div,modq⟩ := UnitaryResearch.BinaryLayers.factor_two_mod_three ft
  have qne : q ≠ 2 := fun e => (Nat.odd_fermatNumber t).not_two_dvd_nat (e ▸ div)
  have big : 5 ≤ q := by have := qp.two_le; omega
  have pos : 0 < n.factorization 2 := by rw [binary]; exact Nat.mul_pos (by positivity) mo.pos
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact pos.ne'
  have fdiv : fermatNumber t ∣ 2 ^ n.factorization 2 + 1 := by
    rw [binary, pow_mul]
    simpa only [fermatNumber,one_pow] using mo.nat_add_dvd_pow_add_pow (2 ^ (2 ^ t)) 1
  have sdvd (p) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← UnitaryResearch.unitary_product hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
  have qdvd := (qp.dvd_mul.mp (div.trans (fdiv.trans (by simpa [add_comm] using sdvd 2 htwo)))).resolve_left
    (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have mem := Nat.mem_primeFactors.mpr ⟨qp,qdvd,hn.2.ne'⟩
  have even : Even (n.factorization q) := by
    rcases Nat.even_or_odd (n.factorization q) with he | ho
    · exact he
    · have hit := (UnitaryResearch.three_hit q _ ho.pos.ne').mpr ⟨modq,ho⟩
      exact (three_free ((Nat.prime_three.dvd_mul.mp (hit.trans (sdvd q mem))).resolve_left (by decide))).elim
  refine ⟨q,mem,big,modq,even,?_,?_⟩
  · obtain ⟨j,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt qp qne div
    exact ⟨j,by rw [eq,Nat.add_sub_cancel,Nat.mul_comm]⟩
  · intro ht
    obtain ⟨j,eq⟩ := Nat.fermat_primeFactors_one_lt t q ht qp div
    exact ⟨j,by rw [eq,Nat.add_sub_cancel,Nat.mul_comm]⟩

theorem finite_three_free_family (B C : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬ 3 ∣ n ∧
      (∃ t m : ℕ, 0 < t ∧ Odd m ∧ m ≤ C ∧ n.factorization 2 = 2 ^ t * m) ∧
      (∀ q ∈ n.primeFactors, 5 ≤ q → q % 3 = 2 → Even (n.factorization q) → q ≤ B)}.Finite := by
  refine ((Set.finite_Iic (B*C + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn,three,⟨t,m,ht,hm,mc,bin⟩,cap⟩
  obtain ⟨q,hq,big,res,even,dvd,_⟩ := fermat_witness hn three ht hm bin
  have qb := cap q hq big res even
  have up := Nat.le_of_dvd (show 0 < q-1 by omega) dvd
  rw [pow_succ] at up
  have total := Nat.mul_le_mul (show 2 ^ t ≤ B by omega) mc
  have cnt := card_primeFactors_le hn
  rw [← Nat.factorization_def _ Nat.prime_two, bin] at cnt
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩

#print axioms fermat_witness
#print axioms finite_three_free_family
end UnitaryResearch.FermatBranch
