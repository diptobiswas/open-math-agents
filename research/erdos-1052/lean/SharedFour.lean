import SharedClassification
import AbundancyExchange
import ConflictPairs

/-! Transfer the uniform shared-prime estimate across the abundancy exchange 45 ↔ 3. -/
namespace UnitaryResearch.SharedFour
open Finset UnitaryResearch.SplitModel UnitaryResearch.ComponentModel
set_option maxHeartbeats 2500000
theorem with_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=2)
    (small : ∑ p ∈ (shared n).erase 3, (1:ℚ)/p ≤ 1/10^12) : n=90 := by
  have has3 : 3∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have c := UnitaryResearch.SieveConstraints.shifted_component_dvd hn has3
  rw [h3] at c
  have five : 5∣n := (show Nat.Prime 5 by decide).dvd_mul.mp
    ((show 5∣1+3^2 by decide).trans c) |>.resolve_left (by decide)
  have has5 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 5 by decide,five,hn.2.ne'⟩
  have e5 : n.factorization 5=1 := by
    have out : 5∉shared n := by
      intro mem
      have hr : 5∈(shared n).erase 3 := mem_erase.mpr ⟨by decide,mem⟩
      have le := single_le_sum (f:=fun p : ℕ => (1:ℚ)/p) (fun p _ => by positivity) hr
      norm_num at le small
      linarith
    have v := UnitaryClosure.local_fact hn has3 (by decide : Nat.Prime 5) (by decide)
      (by rw [X,h3]; decide) out
    rw [X,h3] at v
    exact v.trans (by decide +kernel)
  have nine : 3^2∣n := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr h3.ge
  have fortyfive : 45∣n := (show (3^2:ℕ).Coprime 5 by decide).mul_dvd_of_dvd_of_dvd nine five
  obtain ⟨m,hm⟩ := fortyfive
  have mpos : 0 < m := by have := hn.2; omega
  have vals (p : ℕ) : n.factorization p=(45:ℕ).factorization p+m.factorization p := by
    rw [hm,Nat.factorization_mul (by decide) mpos.ne',Finsupp.add_apply]
  have z3 : m.factorization 3=0 := by have := vals 3; rw [show (45:ℕ).factorization 3=2 by decide +kernel] at this; omega
  have z5 : m.factorization 5=0 := by have := vals 5; rw [show (45:ℕ).factorization 5=1 by decide +kernel] at this; omega
  have cop : (45:ℕ).Coprime m := by
    apply (Nat.disjoint_primeFactors (by decide) mpos.ne').mp
    apply disjoint_left.mpr
    intro p hp q
    rw [show (45:ℕ).primeFactors={3,5} by decide +kernel,mem_insert,mem_singleton] at hp
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at q
    rcases hp with rfl | rfl <;> contradiction
  have reduced := (AbundancyExchange.replace45 mpos cop).mp (hm ▸ hn)
  have incl : shared (3*m) ⊆ (shared n).erase 3 := by
    intro r hr
    have ro := (mem_filter.mp hr).1
    have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro)
    have rn := ne_of_mem_erase ro
    have r3 : r≠3 := by
      intro eq
      subst r
      have rep := twice reduced hr
      rw [Nat.factorization_mul (by decide) mpos.ne',Finsupp.add_apply,z3,show (3:ℕ).factorization 3=1 by decide +kernel] at rep
      omega
    obtain ⟨p,hp,u,hu,diff⟩ := Finset.one_lt_card.mp (mem_filter.mp hr).2
    have supplier (v : ℕ) (hv : v∈suppliers (3*m) r) : v∈n.primeFactors ∧ r∣1+X n v := by
      obtain ⟨vf,div⟩ := mem_filter.mp hv
      have v3 : v≠3 := by
        intro eq
        subst v
        rw [X,Nat.factorization_mul (by decide) mpos.ne',Finsupp.add_apply,z3,
          show (3:ℕ).factorization 3=1 by decide +kernel] at div
        norm_num at div
        exact rn ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow (show r∣2^2 from div)))
      have vm : v∈m.primeFactors := by
        rw [((cop.coprime_dvd_left (show 3∣45 by decide)) : (3:ℕ).Coprime m).primeFactors_mul] at vf
        exact (mem_union.mp vf).resolve_left (by simpa using v3)
      have vz : v∉(45:ℕ).primeFactors := fun h => disjoint_left.mp cop.disjoint_primeFactors h vm
      have zero : (45:ℕ).factorization v=0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization 45 ▸ vz)
      have z : (3:ℕ).factorization v=0 := Nat.factorization_eq_zero_of_not_dvd
        (fun dv => v3 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors vm) Nat.prime_three).mp dv))
      have vn : v∈n.primeFactors := by rw [hm,cop.primeFactors_mul]; exact mem_union_right _ vm
      refine ⟨vn,?_⟩
      rw [X,Nat.factorization_mul (by decide) mpos.ne',Finsupp.add_apply,z,zero_add] at div
      simpa only [X,vals,zero,zero_add] using div
    have hpa := supplier p hp
    have hua := supplier u hu
    exact mem_erase.mpr ⟨r3,ConflictPairs.shared_of_pair hn hpa.1 hua.1 diff rp rn hpa.2 hua.2⟩
  have mass := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℚ)/p) incl (fun _ _ _ => by positivity)).trans small
  have sm : SharedProjection.Thin (3*m) := by
    have e : (1:ℚ)/10^12=SharedProjection.eps := by norm_num [SharedProjection.eps,SharedProjection.K]
    rw [e] at mass
    exact mass
  rcases SharedClassification.classify reduced sm with six|sixty|large
  · omega
  · have md : 5∣m := by omega
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd mpos.ne' md
    omega
  · have md : 5∣m := by omega
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd mpos.ne' md
    omega

theorem classify_four {n : ℕ} :
    (Erdos1052.IsUnitaryPerfect n ∧ n.factorization 3≤2 ∧
      ∑ p ∈ (shared n).erase 3, (1:ℚ)/p ≤ 1/10^12) ↔
    (n=6 ∨ n=60 ∨ n=90 ∨ n=87360) := by
  constructor
  · rintro ⟨hn,bound,small⟩
    by_cases two : n.factorization 3=2
    · exact Or.inr (Or.inr (Or.inl (with_nine hn two small)))
    · have absent : 3∉shared n := fun h => by have := twice hn h; omega
      rw [erase_eq_of_notMem absent] at small
      have ei : (1:ℚ)/10^12=SharedProjection.eps := by norm_num [SharedProjection.eps,SharedProjection.K]
      rw [ei] at small
      rcases SharedClassification.classify hn small with e|e|e <;> simp [e]
  · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨?_,by decide +kernel,by decide +kernel⟩
    · exact (SmallKnown.known_thin (Or.inl rfl)).1
    · exact (SmallKnown.known_thin (Or.inr (Or.inl rfl))).1
    · exact Erdos1052.isUnitaryPerfect_90
    · exact (SmallKnown.known_thin (Or.inr (Or.inr rfl))).1

#print axioms classify_four
#print axioms with_nine
end UnitaryResearch.SharedFour
