import SharedProjection

/-! Exact child powers below the first possible shared prime divisor. -/
namespace UnitaryResearch.SharedParts
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
set_option maxHeartbeats 2000000
theorem parts {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q∈P n) (no : ∀ r∈shared n, ¬r∣q+1) :
    ∃ C⊆nodes n,∃ v : ℕ,0<v ∧ q+1=2^v*(∏ c∈C,c) ∧ ∀ c∈C,c∣q+1 ∧ 2*c≤q+1 := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hq
  let y := q+1
  let R := y.primeFactors.erase 2
  have oy := (component hq).1
  have ev : 2∣y := by dsimp [y]; obtain ⟨k,hk⟩ := oy; omega
  have y0 : y≠0 := by dsimp [y]; omega
  have pf2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,y0⟩
  have data r (hr : r∈R) : r∈clean n ∧ X n r=r^y.factorization r := by
    have pf := mem_of_mem_erase hr
    have side : 1+X n p=y := by dsimp [y]; omega
    have pr := Nat.prime_of_mem_primeFactors pf
    have n2 := ne_of_mem_erase hr
    have dv := Nat.dvd_of_mem_primeFactors pf
    have out : r∉shared n := fun z => no r z dv
    have val := UnitaryClosure.local_fact hn (mem_of_mem_erase hp) pr n2 (side ▸ dv) out
    have dn := (pr.dvd_mul.mp ((side ▸ dv).trans (SieveConstraints.shifted_component_dvd hn (mem_of_mem_erase hp)))).resolve_left
      (fun d => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
    exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩⟩,out⟩,by rw [X,val,side]⟩
  have sub : R⊆clean n := fun r hr => (data r hr).1
  let C := R.image (X n)
  have cn : C⊆nodes n := image_subset_image sub
  have block : (∏ c∈C,c)=∏ r∈R,r^y.factorization r := by
    rw [show C=R.image (X n) from rfl,prod_image (inject.mono (Subset.trans sub sdiff_subset))]
    exact prod_congr rfl (fun r hr => (data r hr).2)
  have all := (Nat.prod_primeFactors_pow_factorization y0)
  rw [←mul_prod_erase _ _ pf2] at all
  refine ⟨C,cn,y.factorization 2,Nat.prime_two.factorization_pos_of_dvd y0 ev,by rw [block]; exact all,?_⟩
  intro c hc
  have dC : (∏ c∈C,c)∣y := by
    rw [block]
    exact ⟨2^y.factorization 2,all.trans (mul_comm _ _)⟩
  have dv : c∣y := (dvd_prod_of_mem id hc).trans dC
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr (component (SplitModel.subset (cn hc))).1.not_two_dvd_nat
  exact ⟨dv,Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd ev dv)⟩

#print axioms parts
end UnitaryResearch.SharedParts
