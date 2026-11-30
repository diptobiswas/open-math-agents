import OddPressure
/-! Odd binary exponents force a uniform reciprocal contribution from shared primes. -/
namespace UnitaryResearch.OddPressure
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 2500000

theorem transfer {n K B E : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (k : 3<K) (high : B≤n.factorization 2) (e : E≤n.factorization 3) (small : mass (shared n)≤1/(K:ℚ))
    (sg : (4/3:ℚ)*(1/K)/(1-1/K)<1) :
    2 ≤ (1+1/(2:ℚ)^B)*(1+1/(3:ℚ)^E)*((16/11)*(1/(1-(4/3)*(1/K)/(1-1/K))))*
      (1/(1-(1/K)*(1/K))) := by
  let W (p : ℕ) : ℚ := 1/(p:ℚ)^n.factorization p
  have kp : (3:ℚ)<K := by exact_mod_cast k
  have sk : (1:ℚ)/K < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have sk0 : 0≤(1:ℚ)/K := by positivity
  have sk2 : (1/(K:ℚ))*(1/K)<1 := by nlinarith [mul_nonneg sk0 (sub_nonneg.mpr sk.le)]
  have out : 3∉shared n := fun hr => k.not_ge (floor (by omega) small hr)
  have c := (absent hn od out).1
  have othercap := rest hn od out small sk sg
  have cap : (∑ p∈shared n,W p)≤(1/(K:ℚ))*(1/K) := by
    have le : (∑ p∈shared n,W p) ≤ ∑ p∈shared n,(1/(K:ℚ))*(1/(p:ℚ)) := by
      apply sum_le_sum
      intro p hp
      have lb : (K:ℚ)≤p := by exact_mod_cast floor (by omega) small hp
      have ep := twice hn hp
      have pw := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ p) ep
      have ge : (K:ℚ)*p ≤ (p:ℚ)^n.factorization p := by nlinarith [mul_le_mul_of_nonneg_right lb (by linarith : (0:ℚ)≤p)]
      calc W p ≤ 1/((K:ℚ)*p) := one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) ge
           _ = _ := by ring
    rw [←mul_sum] at le
    exact le.trans (mul_le_mul_of_nonneg_left small sk0)
  have wb := HarmonicPressure.small_weights (shared n) W (fun p => by dsimp [W]; positivity) _ cap sk2
  have cs : clean n⊆O n := sdiff_subset
  have ab : (∏ p∈clean n,(1+W p))=(1+W 3)*SparseState.abund (other n) := by
    have m : X n 3∈nodes n := mem_image.mpr ⟨3,c,rfl⟩
    have eab : (∏ p∈clean n,(1+W p))=SparseState.abund (nodes n) := by
      unfold SparseState.abund nodes
      rw [prod_image (ComponentModel.inject.mono cs)]
      simp only [X,Nat.cast_pow,W]
    rw [eab]
    unfold SparseState.abund other
    rw [←mul_prod_erase _ _ m]
    simp only [X,Nat.cast_pow,W]
  have ss : shared n⊆O n := filter_subset _ _
  have eq := weight_eq hn
  change (1+W 2)*(∏ p∈O n,(1+W p))=2 at eq
  rw [←prod_sdiff (f:=fun p => 1+W p) ss] at eq
  change (1+W 2)*((∏ p∈clean n,(1+W p))*(∏ p∈shared n,(1+W p)))=2 at eq
  rw [ab,←mul_assoc,←mul_assoc] at eq
  have binary := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) high
  have three := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) e
  have b : 1+W 2≤1+1/(2:ℚ)^B := add_le_add_right (one_div_le_one_div_of_le (by positivity) binary) _
  have t : 1+W 3≤1+1/(3:ℚ)^E := add_le_add_right (one_div_le_one_div_of_le (by positivity) three) _
  have ow : 0≤SparseState.abund (other n) := by unfold SparseState.abund; positivity
  calc 2 = _ := eq.symm
       _ ≤ _ := by
        apply mul_le_mul _ wb (prod_nonneg (fun p _ => by dsimp [W]; positivity)) (by apply mul_nonneg (by positivity) (ow.trans othercap))
        exact mul_le_mul (mul_le_mul b t (by dsimp [W]; positivity) (by positivity)) othercap ow (by positivity)

theorem force {n p e r f : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (pf : p∈n.primeFactors)
    (pe : n.factorization p=e) (pr : r.Prime) (n2 : r≠2)
    (d : r∣1+p^e) (lo : r^f∣1+p^e) (hi : ¬r^(f+1)∣1+p^e) (lt : r<49) : r∈n.primeFactors ∧ n.factorization r=f := by
  have eqp : 1+X n p=1+p^e := by rw [X,pe]
  have out : r∉shared n := fun h => lt.not_ge (floor (K:=49) (by decide) small h)
  have val := UnitaryClosure.local_fact hn pf pr n2 (eqp ▸ d) out
  have dn := (pr.dvd_mul.mp ((eqp ▸ d).trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  refine ⟨Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩,?_⟩
  rw [val,eqp]
  have eq k := pr.pow_dvd_iff_le_factorization (n:=1+p^e) (by positivity) (k:=k)
  have a := (eq f).mp lo
  have b : ¬f+1≤(1+p^e).factorization r := fun h => hi ((eq (f+1)).mpr h)
  omega

theorem collision {n p e u g r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (pf : p∈n.primeFactors) (pe : n.factorization p=e)
    (uf : u∈n.primeFactors) (ue : n.factorization u=g) (pr : r.Prime) (n2 : r≠2) (ne : p≠u)
    (d : r∣1+p^e) (f : r∣1+u^g) (lt : r<49) : False :=
  lt.not_ge (floor (K:=49) (by decide) small (ConflictPairs.shared_of_pair hn pf uf ne pr n2
    (by simpa only [X,pe] using d) (by simpa only [X,ue] using f)))

theorem low1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (e2 : n.factorization 2=1) : n=6 := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : 3∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m3⟩,e3⟩
  have sub : ({3} : Finset ℕ)⊆PrimeForest.simple n := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact s3
  exact (SmallBinary.exact_number_of_perfect hn e2 {3} sub (by decide +kernel)).trans (by decide +kernel)
theorem low3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (e2 : n.factorization 2=3) : False := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem low5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (e2 : n.factorization 2=5) : False := by
  have m2 := two hn
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem low7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : mass (shared n)≤1/49) (e2 : n.factorization 2=7) : False := by
  have m2 := two hn
  obtain ⟨m43, e43⟩ := force (r:=43) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m43 e43
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (six : n≠6) : (1:ℚ)/49 < mass (shared n) := by
  by_contra! small
  by_cases high : 9≤n.factorization 2
  · have out : 3∉shared n := fun hr => by have := floor (K:=49) (by decide) small hr; omega
    have h := fact_pos (mem_of_mem_erase (mem_sdiff.mp (absent hn od out).1).1)
    have total := transfer (K:=49) (B:=9) (E:=1) hn od (by decide) high h small (by norm_num)
    norm_num at total
  · obtain ⟨j,ej⟩ := od
    have opts : n.factorization 2=1 ∨ n.factorization 2=3 ∨ n.factorization 2=5 ∨ n.factorization 2=7 := by omega
    rcases opts with h|h|h|h
    · exact six (low1 hn small h)
    · exact low3 hn small h
    · exact low5 hn small h
    · exact low7 hn small h

#print axioms transfer
#print axioms odd_bound
end UnitaryResearch.OddPressure
