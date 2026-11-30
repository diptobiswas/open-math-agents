import CofactorCatalog
/-! Group shifted odd components by their odd part. Modulo three the
binary exponents within each group lie in a single parity class. -/
namespace UnitaryResearch.CofactorRays
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 2200000
def start (d : ℕ) := if d=1 then 3 else if d%3=1 then 1 else 2
theorem representation {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (hp : p∈O n)
    (eq : oddShift n p=d) : ∃ j : ℕ,1+X n p=(2^(start d)*d)*4^j := by
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have pn:=ne_of_mem_erase hp
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase hp)
  have pd : p∣X n p := dvd_pow_self _ (by omega)
  have xn : ¬3∣X n p := fun h => no3 ((Nat.prime_three.dvd_of_dvd_pow h).trans (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp)))
  have sn : ¬3∣1+X n p := fun h => no3 ((Nat.prime_three.dvd_mul.mp (h.trans (SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hp)))).resolve_left (by decide))
  have res : (1+X n p)%3=2 := by omega
  let i:=(1+X n p).factorization 2
  have fi : 2^i*d=1+X n p := eq ▸ Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  have oi : 0 < i := Nat.prime_two.factorization_pos_of_dvd (by positivity) (by have o : Odd (X n p) := (pp.odd_of_ne_two pn).pow;obtain ⟨t,ht⟩:=o;omega)
  have powmod : 2^i%3=2^(i%2)%3 := by
    have m:=((show Nat.ModEq 3 (2^2) 1 by decide).pow (i/2)).mul (Nat.ModEq.refl (2^(i%2)))
    rw [←pow_mul,←pow_add,show 2*(i/2)+i%2=i by omega,one_pow,one_mul] at m
    exact m
  have m:=congrArg (fun z : ℕ => z%3) fi
  rw [Nat.mul_mod,powmod,res] at m
  have gx : 3≤X n p := (show 3≤p by have :=pp.two_le;omega).trans (Nat.le_self_pow (by omega : n.factorization p≠0) p)
  have class' : start d ≤ i ∧ (i-start d)%2=0 := by
    have ib:=Nat.mod_lt i (by decide : 0<2)
    have db:=Nat.mod_lt d (by decide : 0<3)
    by_cases one : d=1
    · rw [one,mul_one] at fi
      rw [one] at m ⊢
      have notfirst : i≠1 := by rintro eq';rw [eq',pow_one] at fi;omega
      change 3≤ i ∧ (i-3)%2=0
      rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> rw [h] at m <;> norm_num at m <;> omega
    · simp only [start,if_neg one]
      generalize h : d%3=t at m db ⊢
      generalize k : i%2=u at m ib
      interval_cases t <;> interval_cases u <;> (try norm_num at m) <;> (try norm_num) <;> omega
  obtain ⟨j,ej⟩ : 2∣i-start d := Nat.dvd_of_mod_eq_zero class'.2
  refine ⟨j,?_⟩
  have add : i=start d+2*j := by omega
  rw [←fi,add,pow_add,pow_mul]
  ring

theorem ray {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) {d : ℕ} (dp : 0<d) :
    ∑ p∈(O n).filter (fun p => oddShift n p=d),(1:ℚ)/(1+X n p) ≤ (4:ℚ)/(3*2^(start d)*d) := by
  classical
  let T:=(O n).filter (fun p => oddShift n p=d)
  let j (p : ℕ) := if h : p∈T then (representation hn no3 (mem_filter.mp h).1 (mem_filter.mp h).2).choose else 0
  have spec p (hp : p∈T) : 1+X n p=(2^(start d)*d)*4^(j p) := by
    simp only [j,dif_pos hp];exact (representation hn no3 (mem_filter.mp hp).1 (mem_filter.mp hp).2).choose_spec
  have inj : Set.InjOn j (T:Set ℕ) := by
    intro p hp q hq e
    apply ComponentModel.inject (mem_filter.mp hp).1 (mem_filter.mp hq).1
    have h:=spec p hp
    rw [e,←spec q hq] at h;omega
  let K:=T.sup j+1
  have inc : T.image j⊆range K := by
    intro z hz;obtain ⟨p,hp,rfl⟩:=mem_image.mp hz;exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))
  have sums (k : ℕ) : (∑ i∈range k,(1/4:ℚ)^i)=(4/3)*(1-(1/4:ℚ)^k) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ,ih,pow_succ];ring
  have weigh p (hp : p∈T) : (1:ℚ)/(1+X n p)=(1/((2:ℚ)^start d*d))*(1/4:ℚ)^(j p) := by
    have a : (1+(X n p:ℚ))=(2^(start d)*d:ℚ)*4^(j p) := by exact_mod_cast spec p hp
    rw [a,div_pow,one_pow];ring
  change ∑p∈T,_≤_
  rw [sum_congr rfl weigh,←mul_sum,←sum_image inj]
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=fun i => (1/4:ℚ)^i) inc (fun _ _ _ => by positivity)
  rw [sums] at hsum
  have h' : ∑ i∈T.image j,(1/4:ℚ)^i≤4/3 := by linarith [pow_nonneg (by norm_num : (0:ℚ)≤1/4) K]
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_
  apply le_of_eq
  ring
#print axioms ray
end UnitaryResearch.CofactorRays
