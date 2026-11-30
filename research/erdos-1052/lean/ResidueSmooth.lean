import SmoothMass

/-! Bound the mass of odd smooth numbers, and retain the correct parity
of the power of two on each ray of shifted numerators avoiding three. -/
namespace UnitaryResearch.ResidueSmooth
open Finset
set_option maxHeartbeats 2000000

def smooth (R : Finset ℕ) (N : ℕ) := (Icc 1 N).filter (fun d => d.primeFactors⊆R)
def mass (T : Finset ℕ) := ∑ d∈T,(1:ℚ)/d

theorem smooth_bound {R : Finset ℕ} {N : ℕ} (pos : 1 ≤ N) {s : ℚ} (small : mass R  ≤  s) (s1 : s < 1) :
    mass ((smooth R N).erase 1)  ≤  s/(1-s) := by
  classical
  let T := smooth R N
  let A := T.erase 1
  let tag (d : ℕ) := (d.minFac,d/d.minFac)
  let f (v : ℕ×ℕ) : ℚ := (1/(v.1:ℚ))*(1/(v.2:ℚ))
  have data d (hd : d∈A) : 2 ≤ d ∧ d ≤ N ∧ d.primeFactors⊆R := by
    obtain ⟨ne,ht⟩ := mem_erase.mp hd
    obtain ⟨h,sub⟩ := mem_filter.mp ht
    have := mem_Icc.mp h
    exact ⟨by omega,this.2,sub⟩
  have member d (hd : d∈A) : tag d∈R ×ˢ T := by
    obtain ⟨lo,hi,sub⟩ := data d hd
    have pr := Nat.minFac_prime (show d≠1 by omega)
    have dv := Nat.minFac_dvd d
    have dd := Nat.div_dvd_of_dvd dv
    have dp := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < d) dv) pr.pos
    refine mem_product.mpr ⟨sub (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩),mem_filter.mpr
      ⟨mem_Icc.mpr ⟨dp,(Nat.div_le_self _ _).trans hi⟩,?_⟩⟩
    intro p hp
    exact sub (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans dd,by omega⟩)
  have inj : Set.InjOn tag (A:Set ℕ) := by
    intro x hx y hy eq
    simpa only [tag,Nat.mul_div_cancel' (Nat.minFac_dvd _)] using congrArg (fun v : ℕ×ℕ => v.1*v.2) eq
  have cross : mass A ≤ mass R*mass T := by
    calc mass A = ∑ v∈A.image tag,f v := by
           rw [sum_image inj]
           apply sum_congr rfl
           intro d _
           have ed : ((d.minFac:ℚ)*(d/d.minFac:ℕ))=d := by exact_mod_cast Nat.mul_div_cancel' (Nat.minFac_dvd d)
           simp only [f,tag,one_div_mul_one_div,ed]
         _  ≤  ∑ v∈R ×ˢ T,f v := sum_le_sum_of_subset_of_nonneg
           (fun v hv => by obtain ⟨d,hd,rfl⟩ := mem_image.mp hv; exact member d hd)
           (fun v _ _ => by dsimp [f]; positivity)
         _ = _ := by simp [f,mass,sum_product,mul_sum,sum_mul]; exact sum_comm
  have one : 1∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,pos⟩,by simp⟩
  have spl := add_sum_erase T (fun d : ℕ => (1:ℚ)/d) one
  change 1/(1:ℚ)+mass A=mass T at spl
  norm_num at spl
  have up := cross.trans (mul_le_mul_of_nonneg_right small (show 0 ≤ mass T from sum_nonneg (fun _ _ => by positivity)))
  change mass A ≤ _
  apply (le_div_iff₀ (by linarith)).mpr
  rw [←spl] at up
  linarith only [up]

private theorem series (k : ℕ) : (∑ j∈range k,(1/4:ℚ)^j) ≤ 4/3 := by
  have eq (i : ℕ) : (∑ j∈range i,(1/4:ℚ)^j)=4/3-(4/3)*(1/4:ℚ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih => rw [sum_range_succ,ih,pow_succ]; ring
  linarith [eq k,pow_nonneg (by norm_num : (0:ℚ) ≤ 1/4) k]

theorem ray (L : Finset ℕ) (C : ℕ) (c0 : 0 < C) (grid : ∀ q∈L,∃ j : ℕ,q+1=C*4^j) :
    (∑ q∈L,(2:ℚ)/(q+1)) ≤ 2/(C:ℚ)*(4/3) := by
  classical
  let i q := if h : ∃ j : ℕ,q+1=C*4^j then h.choose else 0
  have spec q (hq : q∈L) : q+1=C*4^(i q) := by simpa [i,dif_pos (grid q hq)] using (grid q hq).choose_spec
  have inj : Set.InjOn i (L:Set ℕ) := by
    intro p hp q hq eq
    have x := (spec p hp).trans ((congrArg (fun k : ℕ => C*4^k) eq).trans (spec q hq).symm)
    omega
  let K := L.sup i + 1
  have sub : L.image i ⊆ range K := fun k hk => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hq))
  calc _ = (2/(C:ℚ))*(∑ j∈L.image i,(1/4:ℚ)^j) := by
         rw [mul_sum,sum_image inj]
         apply sum_congr rfl
         intro q hq
         have eq : (q:ℚ)+1=C*(4:ℚ)^i q := by exact_mod_cast spec q hq
         rw [eq,div_pow,one_pow]
         ring
       _  ≤  _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (series K)) (by positivity)

theorem binary_mod (v : ℕ) : 2^v%3=if v%2=0 then 1 else 2 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> rename_i h <;> split <;> rename_i k <;> omega

theorem by_odd_part (L : Finset ℕ) (m : ℕ) (mp : 0 < m) (hL : ∀ q∈L,q%3=1 ∧ ∃ v : ℕ,1 ≤ v ∧ q+1=2^v*m) :
    (∑ q∈L,(2:ℚ)/(q+1))  ≤  (4/3)*(1/(m:ℚ)) := by
  have row q (hq : q∈L) : ∃ v : ℕ,1 ≤ v ∧ q+1=2^v*m ∧ (v%2=0 ↔ m%3=2) := by
    obtain ⟨res,v,lo,eq⟩ := hL q hq
    have modq : (q+1)%3=2 := by omega
    rw [eq,Nat.mul_mod,binary_mod] at modq
    refine ⟨v,lo,eq,?_⟩
    split at modq <;> rename_i h <;> omega
  by_cases h : m%3=2
  · have b := ray L (4*m) (by omega) (by
      intro q hq
      obtain ⟨v,lo,eq,par⟩ := row q hq
      have := par.mpr h
      have e : v=2*((v-2)/2)+2 := by omega
      refine ⟨(v-2)/2,?_⟩
      conv_lhs => rw [eq,e,pow_add,pow_mul]
      ring)
    push_cast at b
    have mq : (0:ℚ) < m := by exact_mod_cast mp
    apply b.trans
    field_simp
    linarith
  · have b := ray L (2*m) (by omega) (by
      intro q hq
      obtain ⟨v,lo,eq,par⟩ := row q hq
      have := mt par.mp h
      have e : v=2*(v/2)+1 := by omega
      refine ⟨v/2,?_⟩
      conv_lhs => rw [eq,e,pow_add,pow_mul]
      ring)
    push_cast at b
    exact b.trans_eq (by ring)
#print axioms smooth_bound
#print axioms by_odd_part
end UnitaryResearch.ResidueSmooth
