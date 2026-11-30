import CofactorTernary
/-! Among the components that are one or three modulo eight, the odd
part d of the shift determines its full value, including its power of two. -/
namespace UnitaryResearch.CofactorTernaryWeights
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTernary
set_option maxHeartbeats 1900000
def debit (d : ℕ) : ℚ:=if d%3=2 then 1/(4*d) else if d%4=3 then 1/(2*d) else 0
def raw (d : ℕ) : ℚ:=1/(2*d)-debit d
def plus (p : ℕ) : ℚ:=if p%24=7 ∨ p%24=13 then 1/(p+1) else 0
theorem debit_pos (d : ℕ) : 0≤debit d := by unfold debit;split <;> (try split) <;> positivity
theorem plus_pos (p : ℕ) : 0≤plus p := by unfold plus;split <;> positivity
theorem spec {n p : ℕ} (no : ¬3∣cof n) (hp : p∈ordinary n) :
    let d:=oddShift n p
    d≠1 ∧ ((d%12=1 ∧ 1+X n p=2*d) ∨ (d%3=2 ∧ 1+X n p=4*d)) := by
  obtain ⟨aw,cls⟩:=mem_filter.mp hp
  have six':=six no aw
  let d:=oddShift n p
  let i:=(1+X n p).factorization 2
  have st : 2^i*d=1+X n p := Nat.ordProj_mul_ordCompl_eq_self _ _
  rcases cls with c|c
  · have up : i≤1 := by
      by_contra! hi
      have dv:=(Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+X n p≠0)).mpr (show 2≤ i by omega)
      change 4∣1+X n p at dv
      omega
    have lo : 1≤ i := Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
    rw [show i=1 by omega,pow_one] at st
    change d≠1 ∧ _
    exact ⟨by omega,Or.inl ⟨by omega,st.symm⟩⟩
  · have lo : 2≤ i := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (show 4∣1+X n p by omega)
    have up : i≤2 := by
      by_contra! hi
      have dv:=(Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+X n p≠0)).mpr (show 3≤ i by omega)
      change 8∣1+X n p at dv
      omega
    rw [show i=2 by omega,show (2:ℕ)^2=4 by decide] at st
    change d≠1 ∧ _
    exact ⟨by omega,Or.inr ⟨by omega,st.symm⟩⟩
theorem raw_nonneg {d : ℕ} (dp : 0<d) : 0≤raw d := by
  unfold raw debit;split <;> (try split) <;> field_simp <;> linarith
theorem ordin {n : ℕ} (no : ¬3∣cof n) :
    (∑p∈ordinary n,(1:ℚ)/(1+X n p))+(∑p∈(cof n).primeFactors,debit p)≤((∑d∈(cof n).divisors,(1:ℚ)/d)-1)/2 := by
  let D:=(cof n).divisors.erase 1
  have inc : (ordinary n).image (oddShift n)⊆D := by
    intro d hd;obtain ⟨p,hp,rfl⟩:=mem_image.mp hd
    exact mem_erase.mpr ⟨(spec no hp).1,Nat.mem_divisors.mpr ⟨dvd_prod_of_mem (oddShift n) (mem_of_mem_erase (mem_filter.mp hp).1),(positive n).ne'⟩⟩
  have inj : Set.InjOn (oddShift n) (ordinary n:Set ℕ) := by
    intro p hp q hq eq
    apply ComponentModel.inject (mem_of_mem_erase (mem_filter.mp hp).1) (mem_of_mem_erase (mem_filter.mp hq).1)
    have f:=(spec no hp).2;rw [eq] at f
    rcases f with ⟨m1,e1⟩|⟨m1,e1⟩ <;> rcases (spec no hq).2 with ⟨m2,e2⟩|⟨m2,e2⟩ <;> omega
  have eq p (hp : p∈ordinary n) : (1:ℚ)/(1+X n p)=raw (oddShift n p) := by
    rcases (spec no hp).2 with ⟨m,id⟩|⟨m,id⟩
    · have cast : 1+(X n p:ℚ)=2*(oddShift n p) := by exact_mod_cast id
      simp [raw,debit,show oddShift n p%3≠2 by omega,show oddShift n p%4≠3 by omega,cast]
    · have cast : 1+(X n p:ℚ)=4*(oddShift n p) := by exact_mod_cast id
      simp only [raw,debit,if_pos m,cast];ring
  rw [sum_congr rfl eq,←sum_image inj]
  have rawBound:=sum_le_sum_of_subset_of_nonneg (f:=raw) inc (fun d hd _ => raw_nonneg (Nat.pos_of_mem_divisors (mem_of_mem_erase hd)))
  have sub : (cof n).primeFactors⊆D := fun d hd => mem_erase.mpr ⟨(Nat.prime_of_mem_primeFactors hd).ne_one,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hd,(positive n).ne'⟩⟩
  have db:=sum_le_sum_of_subset_of_nonneg (f:=debit) sub (fun d _ _ => debit_pos d)
  have one : 1∈(cof n).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,(positive n).ne'⟩
  rw [←add_sum_erase _ _ one]
  have split : (∑d∈D,raw d)=(1/2)*(∑d∈D,(1:ℚ)/d)-∑d∈D,debit d := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro d _;unfold raw;ring
  change _≤((1:ℚ)/1+(∑d∈D,(1:ℚ)/d)-1)/2
  linarith only [rawBound,db,split]
#print axioms ordin
end UnitaryResearch.CofactorTernaryWeights
