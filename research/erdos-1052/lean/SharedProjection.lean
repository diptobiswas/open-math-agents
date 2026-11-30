import UnitaryClosure
import SharedTail

/-! Control the contribution of shared prime powers and mixed terminal roots
without restricting the number or multiplicities of either. -/
namespace UnitaryResearch.SharedProjection
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
open UnitaryResearch.ResidueSmooth UnitaryResearch.SmoothMass
open UnitaryResearch.SparseState (abund)
open UnitaryResearch.SparseKernel (weight)
set_option maxHeartbeats 2000000

def K : ℕ := 10^12
def eps : ℚ := 1/K
def Thin (n : ℕ) := mass (shared n) ≤ eps

theorem floor {n r : ℕ} (small : Thin n) (hr : r∈shared n) : K ≤ r := by
  have le := single_le_sum (f:=fun p : ℕ => (1:ℚ)/p) (fun p _ => by positivity) hr
  have rp := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hr).1)).pos
  have pos : (0:ℚ) < r := by exact_mod_cast rp
  have bound : (1:ℚ)/r ≤ 1/K := le.trans small
  have kpos : (0:ℚ) < K := by norm_num [K]
  have leq := (div_le_div_iff₀ pos kpos).mp bound
  simp only [one_mul] at leq
  exact_mod_cast leq

theorem nohit {n q H : ℕ} (small : Thin n) (hq : q∈P n) (lt : q < H) (cut : H < 2*K) :
    ∀ r∈shared n,¬r∣q+1 := by
  intro r hr dv
  have lo := floor small hr
  have ro := (mem_filter.mp hr).1
  have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro)
  have odd := rp.odd_of_ne_two (ne_of_mem_erase ro)
  have parity : 2∣q+1 := by obtain ⟨j,eq⟩ := (component hq).1; omega
  have joint := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd parity dv
  have le := Nat.le_of_dvd (by omega : 0 < q+1) joint
  omega

theorem bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : Thin n) :
    2*(1-eps) ≤ (1+1/(2:ℚ)^n.factorization 2)*abund (nodes n) ∧
    (1+1/(2:ℚ)^n.factorization 2)*abund (nodes n) ≤ 2 := by
  let w (p : ℕ) : ℚ := 1/(X n p:ℚ)
  have sub : shared n⊆O n := filter_subset _ _
  have part := prod_sdiff (f:=fun p => 1+w p) sub
  have img : (∏ p∈clean n,(1+w p))=abund (nodes n) := by
    unfold nodes abund; rw [prod_image (inject.mono (show clean n ⊆ O n from sdiff_subset))]
  have all : (∏ p∈O n,(1+w p))=abund (P n) := by unfold P abund; rw [prod_image inject]
  change (∏ p∈clean n,(1+w p))*(∏ p∈shared n,(1+w p))=_ at part
  rw [img,all] at part
  have eq := balance hn
  rw [←part,←mul_assoc] at eq
  have loc : ∀ p∈shared n,w p ≤ 1/(p:ℚ) := by
    intro p hp
    have pf := mem_of_mem_erase (mem_filter.mp hp).1
    have ge := Nat.le_self_pow (show n.factorization p≠0 by have := twice hn hp; omega) p
    have pos := (Nat.prime_of_mem_primeFactors pf).pos
    exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast ge)
  have sm := (sum_le_sum loc).trans small
  have e1 : eps < 1 := by norm_num [eps,K]
  have cap := HarmonicPressure.small_weights (shared n) w (fun _ => by dsimp [w]; positivity) eps sm e1
  have lower : 1 ≤ ∏ p∈shared n,(1+w p) := one_le_prod (fun p _ => le_add_of_nonneg_right (by dsimp [w]; positivity))
  have pos : 0 ≤ (1+1/(2:ℚ)^n.factorization 2)*abund (nodes n) := by unfold abund; positivity
  have up := mul_le_mul_of_nonneg_left cap pos
  have down := mul_le_mul_of_nonneg_left lower pos
  rw [eq] at up down
  rw [mul_one] at down
  exact ⟨(le_div_iff₀ (sub_pos.mpr e1)).mp (by simpa only [one_div,div_eq_mul_inv,one_mul] using up),down⟩

theorem mixed {n : ℕ} (small : Thin n) (L : Finset ℕ)
    (info : ∀ q∈L,Odd q ∧ 2 ≤ q ∧ ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈shared n)
    (hit : ∀ q∈L,∃ r∈shared n,r∣q+1) :
    (∏ q∈L,weight q)  ≤  1/(1-(2*eps/(1-eps))) := by
  let R := shared n
  let N := L.sup id+1
  have members : L.image (fun q => q+1)⊆SmoothMass.mixed R (evenSmooth R N) := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨odd,_,cl⟩ := info q hq
    have mx : q ≤ L.sup id := le_sup (f:=id) hq
    obtain ⟨i,ei⟩ := odd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [N]; omega⟩,by omega,
      fun p hp ne => cl p (Nat.prime_of_mem_primeFactors hp) ne (Nat.dvd_of_mem_primeFactors hp)⟩,hit q hq⟩
  have s := mixed_bound_general R N (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1),
    ne_of_mem_erase (mem_filter.mp hp).1⟩) eps (by norm_num [eps,K]) (by norm_num [eps,K]) small
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (2:ℚ)/d) members (fun _ _ _ => by positivity)
  rw [sum_image (by intro x _ y _ eq; change x+1=y+1 at eq; omega)] at le
  apply ForestGeometry.union_product (fun q hq => (info q hq).2.1) _ _ (by norm_num [eps,K])
  simpa only [Nat.cast_add,Nat.cast_one] using le.trans s

#print axioms bounds
#print axioms mixed
end UnitaryResearch.SharedProjection
