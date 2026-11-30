import OddBinaryPressure
/-! Shared-prime bounds from the unique binary supplier of three. -/
namespace UnitaryResearch.AllNodes
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (path_bound B_step one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 2500000

theorem forestOn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ} (sub : S ⊆ P n)
    (shut : ∀ {q r : ℕ},q∈S → r.Prime → r≠2 → r∣q+1 → r∉shared n → X n r∈nodes n → X n r∈S) :
    ∃ L⊆S,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund S≤∏ q∈L,weight q := by
  classical
  let link (q c : ℕ) := c∈S ∧ c∈nodes n ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have base q (hq : q∈S) := (component (sub hq)).2.2
  have zero : 0∉S := fun h => by have := base _ h; omega
  have gs q (mem : g q∈S) : link q (g q) := by
    by_cases hit : ∃ c,link q c
    · simpa [g,dif_pos hit] using hit.choose_spec
    · simp [g,hit,zero] at mem
  let L := S.filter (fun q => g q∉S)
  refine ⟨L,filter_subset _ _,?_,?_⟩
  · intro q hq r pr ne dv
    obtain ⟨hs,abs⟩ := mem_filter.mp hq
    by_contra out
    have h : ∃ c,link q c := by
      obtain ⟨hc,cd,cl⟩ := child hn (sub hs) pr ne dv out
      exact ⟨_,shut hs pr ne dv out hc,hc,cd,cl⟩
    exact abs (by simpa [g,dif_pos h] using h.choose_spec.1)
  · apply path_bound g SparseKernel.weight S.card S rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q _ mem
      have := (gs q mem).2.2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent (gs q mem).2.1 (sub hq) (sub hr) (gs q mem).2.2.1 (eq ▸ (gs r (eq ▸ mem)).2.2.1)
    · exact fun q hq => one_add_le_B (by have := base q hq; omega)
    · exact fun q _ mem => B_step (by have := base _ mem; omega) (gs q mem).2.2.2


def withoutThree (n : ℕ) := (P n).erase (X n 3)
theorem residues {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2))
    (out : 3∉shared n) (qo : q∈withoutThree n) : 7≤q ∧ q%3=1 ∧ Odd q ∧ IsPrimePow q := by
  obtain ⟨c,miss⟩ := OddPressure.absent hn odd out
  have qp := mem_of_mem_erase qo
  have no : ¬3∣q := by
    obtain ⟨p,hp,ep⟩ := mem_image.mp qp
    intro d
    have pd := Nat.prime_three.dvd_of_dvd_pow (show 3∣p^n.factorization p by change 3∣X n p; rwa [ep])
    have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))).mp pd
    exact (ne_of_mem_erase qo) (by rw [←ep,←pe])
  have no' := miss q qp
  have od := (component qp).1
  have lo := (component qp).2.2
  obtain ⟨j,hj⟩ := od
  have res : q%3=1 := by omega
  have high : 7≤q := by by_contra! low; interval_cases q <;> norm_num at * <;> omega
  exact ⟨high,res,⟨j,hj⟩,(component qp).2.1⟩

theorem oddForest {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2)) (out : 3∉shared n) :
    ∃ L⊆withoutThree n,(∀ q∈L,∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n) ∧
    SparseState.abund (withoutThree n)≤∏ q∈L,weight q := by
  obtain ⟨c,miss⟩ := OddPressure.absent hn odd out
  apply forestOn hn (erase_subset _ _)
  intro q r hq pr ne dv _ mem
  apply mem_erase.mpr
  refine ⟨?_,SplitModel.subset mem⟩
  intro eq
  obtain ⟨w,hw,hwq⟩ := mem_image.mp (mem_of_mem_erase hq)
  have hshift : q+1=1+X n w := by omega
  have rd := (pr.dvd_mul.mp (dv.trans (hshift ▸ SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hw)))).resolve_left
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have eqr := inject (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,rd,hn.2.ne'⟩⟩) (mem_sdiff.mp c).1 eq
  exact miss q (mem_of_mem_erase hq) (eqr ▸ dv)

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (three : 3∈O n) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(3:ℚ)^n.factorization 3)*SparseState.abund (withoutThree n)=2 := by
  have eq := weight_eq hn
  have ab : (∏ p∈O n,(1+1/(p:ℚ)^n.factorization p))=SparseState.abund (P n) := by
    unfold SparseState.abund P
    rw [prod_image inject]
    simp [X]
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p∈O n,(1+1/(p:ℚ)^n.factorization p))=2 at eq
  rw [ab] at eq
  have m : X n 3∈P n := mem_image.mpr ⟨3,three,rfl⟩
  unfold SparseState.abund at eq
  rw [←mul_prod_erase _ _ m,←mul_assoc] at eq
  norm_num only [X,Nat.cast_pow,Nat.cast_ofNat,withoutThree,SparseState.abund] at eq ⊢
  exact eq

#print axioms oddForest
#print axioms balance
end UnitaryResearch.AllNodes
