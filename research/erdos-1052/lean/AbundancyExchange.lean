import SparseClassification

/-! Coprime factors with identical unitary abundancy can be exchanged.
Removing 3²·5 and restoring 3 reduces an entire new family to the sparse theorem. -/
namespace UnitaryResearch.AbundancyExchange
open Finset UnitaryResearch.PrimePowerBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)

def unitarySum (a : ℕ) := ∏ p ∈ a.primeFactors, (1+p^a.factorization p)

theorem perfect_iff {a : ℕ} (apos : 0<a) : Erdos1052.IsUnitaryPerfect a ↔ unitarySum a=2*a := by
  constructor
  · exact UnitaryResearch.unitary_product
  · intro h
    have eq := sum_udiv_eq_sum_proper_add apos.ne'
    rw [sum_udiv_eq_prod apos.ne',show (∏ p ∈ a.primeFactors, _) = 2*a from h] at eq
    exact ⟨by omega,apos⟩

private theorem fact_zero {p a : ℕ} (absent : p∉a.primeFactors) : a.factorization p=0 := by
  by_contra h
  exact absent (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr h)

theorem unitarySum_mul {a b : ℕ} (a0 : a≠0) (b0 : b≠0) (cop : a.Coprime b) :
    unitarySum (a*b)=unitarySum a*unitarySum b := by
  have dis := Finset.disjoint_left.mp cop.disjoint_primeFactors
  simp only [unitarySum,cop.primeFactors_mul,prod_union cop.disjoint_primeFactors,
    Nat.factorization_mul a0 b0,Finsupp.add_apply]
  congr 1
  · apply prod_congr rfl
    intro p hp; rw [fact_zero (dis hp),add_zero]
  · apply prod_congr rfl
    intro p hp; rw [fact_zero (fun h => dis h hp),zero_add]

theorem exchange {u v m : ℕ} (up : 0<u) (vp : 0<v) (mp : 0 < m)
    (uc : u.Coprime m) (vc : v.Coprime m) (ratio : unitarySum u*v=unitarySum v*u) :
    Erdos1052.IsUnitaryPerfect (u*m) ↔ Erdos1052.IsUnitaryPerfect (v*m) := by
  rw [perfect_iff (Nat.mul_pos up mp),perfect_iff (Nat.mul_pos vp mp),
      unitarySum_mul up.ne' mp.ne' uc,unitarySum_mul vp.ne' mp.ne' vc]
  constructor
  · intro eq
    apply Nat.eq_of_mul_eq_mul_right up
    calc
      _ = (unitarySum u*unitarySum m)*v := by rw [show unitarySum v*unitarySum m*u = (unitarySum v*u)*unitarySum m by ring,←ratio]; ring
      _ = _ := by rw [eq]; ring
  · intro eq
    apply Nat.eq_of_mul_eq_mul_right vp
    calc
      _ = (unitarySum v*unitarySum m)*u := by rw [show unitarySum u*unitarySum m*v = (unitarySum u*v)*unitarySum m by ring,ratio]; ring
      _ = _ := by rw [eq]; ring

theorem replace45 {m : ℕ} (mp : 0 < m) (cop : (45:ℕ).Coprime m) :
    Erdos1052.IsUnitaryPerfect (45*m) ↔ Erdos1052.IsUnitaryPerfect (3*m) :=
  exchange (by decide) (by decide) mp cop (cop.coprime_dvd_left (by decide)) (by decide +kernel)

theorem with_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=2)
    (small : ∑ p ∈ (repeatedOdd n).erase 3, (1:ℚ)/p ≤ 1/10^13) : n=90 := by
  have has3 : 3∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  have c := UnitaryResearch.SieveConstraints.shifted_component_dvd hn has3
  rw [h3] at c
  have five : 5∣n := (show Nat.Prime 5 by decide).dvd_mul.mp
    ((show 5∣1+3^2 by decide).trans c) |>.resolve_left (by decide)
  have has5 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 5 by decide,five,hn.2.ne'⟩
  have e5 : n.factorization 5=1 := by
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hn.2.ne' five
    by_contra h
    have h5 : 5 ∈ (repeatedOdd n).erase 3 := mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨has5,by decide,by omega⟩⟩
    have le := single_le_sum (f:=fun p : ℕ => (1:ℚ)/p) (fun _ _ => by positivity) h5
    norm_num at small le
    linarith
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
  have reduced := (replace45 mpos cop).mp (hm ▸ hn)
  have incl : repeatedOdd (3*m) ⊆ (repeatedOdd n).erase 3 := by
    intro p hp
    obtain ⟨pp,hp2,ep⟩ := mem_filter.mp hp
    have f : (3*m).factorization p=(3:ℕ).factorization p + m.factorization p := by
      rw [Nat.factorization_mul (by decide) mpos.ne', Finsupp.add_apply]
    have p3 : p≠3 := by
      rintro rfl
      rw [f,z3,show (3:ℕ).factorization 3=1 by decide +kernel] at ep
      omega
    have z : (3:ℕ).factorization p=0 := fact_zero (by simpa using p3)
    have lower : 2≤n.factorization p := by rw [vals]; rw [f,z,zero_add] at ep; omega
    exact mem_erase.mpr ⟨p3,mem_filter.mpr ⟨Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega),hp2,lower⟩⟩
  have mass := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (1:ℚ)/p) incl (fun _ _ _ => by positivity)).trans small
  rcases SparseClassification.classify.mp ⟨reduced,mass⟩ with six|sixty|large
  · omega
  · have md : 5∣m := by omega
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd mpos.ne' md
    omega
  · have md : 5∣m := by omega
    have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd mpos.ne' md
    omega

theorem classify_four {n : ℕ} :
    (Erdos1052.IsUnitaryPerfect n ∧ n.factorization 3≤2 ∧
      ∑ p ∈ (repeatedOdd n).erase 3, (1:ℚ)/p ≤ 1/10^13) ↔
    (n=6 ∨ n=60 ∨ n=90 ∨ n=87360) := by
  constructor
  · rintro ⟨hn,bound,small⟩
    by_cases two : n.factorization 3=2
    · exact Or.inr (Or.inr (Or.inl (with_nine hn two small)))
    · have absent : 3∉repeatedOdd n := fun h => by have := (mem_filter.mp h).2.2; omega
      rw [erase_eq_of_notMem absent] at small
      rcases SparseClassification.classify.mp ⟨hn,small⟩ with e|e|e <;> simp [e]
  · rintro (rfl|rfl|rfl|rfl) <;> refine ⟨?_,by decide +kernel,by decide +kernel⟩
    · exact (SparseClassification.classify.mpr (Or.inl rfl)).1
    · exact (SparseClassification.classify.mpr (Or.inr (Or.inl rfl))).1
    · exact Erdos1052.isUnitaryPerfect_90
    · exact (SparseClassification.classify.mpr (Or.inr (Or.inr rfl))).1

#print axioms classify_four
#print axioms exchange
#print axioms with_nine
end UnitaryResearch.AbundancyExchange
