import SplitPressure

/-! Charge the odd part of each marked terminal to a prime dividing it. -/
namespace UnitaryResearch.MarkedSmooth
open Finset UnitaryResearch.ResidueSmooth
set_option maxHeartbeats 2000000

theorem charged {A R S : Finset ℕ} {N : ℕ} (np : 1 ≤ N) (sub : A⊆smooth S N)
    (hit : ∀ d∈A,∃ r∈R,r.Prime ∧ r∣d) {s t : ℚ} (sb : mass S ≤ s) (s1 : s < 1) (tb : mass R ≤ t) :
    mass A ≤ t/(1-s) := by
  classical
  let T := smooth S N
  let r (d : ℕ) := if h : ∃ p∈R,p.Prime ∧ p∣d then h.choose else 0
  have good d (hd : d∈A) : r d∈R ∧ (r d).Prime ∧ r d∣d := by simpa [r,dif_pos (hit d hd)] using (hit d hd).choose_spec
  let tag (d : ℕ) := (r d,d/r d)
  let f (v : ℕ×ℕ) : ℚ := (1/(v.1:ℚ))*(1/(v.2:ℚ))
  have reconstruct d (hd : d∈A) : r d*(d/r d)=d := Nat.mul_div_cancel' (good d hd).2.2
  have member d (hd : d∈A) : tag d∈R ×ˢ T := by
    obtain ⟨rr,pr,dv⟩ := good d hd
    obtain ⟨hh,ps⟩ := mem_filter.mp (sub hd)
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    have dd := Nat.div_dvd_of_dvd dv
    refine mem_product.mpr ⟨rr,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd lo dv) pr.pos,(Nat.div_le_self _ _).trans hi⟩,?_⟩⟩
    intro p hp
    exact ps (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans dd,by omega⟩)
  have inj : Set.InjOn tag (A:Set ℕ) := by
    intro x hx y hy eq
    exact (reconstruct x hx).symm.trans ((congrArg (fun v : ℕ×ℕ => v.1*v.2) eq).trans (reconstruct y hy))
  have upper : mass A ≤ mass R*mass T := by
    calc mass A = ∑ v∈A.image tag,f v := by
           rw [sum_image inj]
           apply sum_congr rfl
           intro d hd
           have ed : ((r d:ℚ)*(d/r d:ℕ))=d := by exact_mod_cast reconstruct d hd
           simp only [f,tag,one_div_mul_one_div,ed]
         _  ≤  ∑ v∈R ×ˢ T,f v := sum_le_sum_of_subset_of_nonneg
           (fun v hv => by obtain ⟨d,hd,rfl⟩ := mem_image.mp hv; exact member d hd)
           (fun v _ _ => by dsimp [f]; positivity)
         _ = _ := by simp [f,mass,sum_product,mul_sum,sum_mul]; exact sum_comm
  have rest := smooth_bound np sb s1
  have one : 1∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,np⟩,by simp⟩
  have spl := add_sum_erase T (fun d : ℕ => (1:ℚ)/d) one
  change 1/(1:ℚ)+mass (T.erase 1)=mass T at spl
  norm_num at spl
  have total : mass T ≤ 1/(1-s) := by
    have low := (le_div_iff₀ (sub_pos.mpr s1)).mp rest
    change mass (T.erase 1)*(1-s) ≤ s at low
    apply (le_div_iff₀ (sub_pos.mpr s1)).mpr
    rw [←spl]
    nlinarith only [low]
  have mr : 0 ≤ mass R := sum_nonneg (fun _ _ => by positivity)
  exact upper.trans ((mul_le_mul tb total (sum_nonneg (fun _ _ => by positivity)) (mr.trans tb)).trans_eq (by ring))

theorem terminal {L R S : Finset ℕ}
    (data : ∀ q∈L,Odd q ∧ q%3=1 ∧ ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈S)
    (hit : ∀ q∈L,∃ r∈R,r.Prime ∧ r≠2 ∧ r∣q+1)
    {s t : ℚ} (sb : mass S ≤ s) (s1 : s < 1) (tb : mass R ≤ t) :
    (∑ q∈L,(2:ℚ)/(q+1))  ≤  (4/3)*(t/(1-s)) := by
  classical
  have part (q : ℕ) : ∃ m : ℕ,Odd m ∧ ∃ v : ℕ,q+1=2^v*m := by
    obtain ⟨v,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1≠0 by omega)
    exact ⟨m,odd,v,eq⟩
  let m (q : ℕ) := (part q).choose
  have props q (hq : q∈L) : Odd (m q) ∧ ∃ v : ℕ,1 ≤ v ∧ q+1=2^v*m q := by
    obtain ⟨odd,v,eq⟩ := (show Odd (m q) ∧ ∃ v : ℕ,q+1=2^v*m q from (part q).choose_spec)
    refine ⟨odd,v,?_,eq⟩
    by_contra! zero
    rw [show v=0 by omega,pow_zero,one_mul] at eq
    obtain ⟨i,hi⟩ := (data q hq).1
    obtain ⟨j,hj⟩ := odd
    omega
  let N := L.sup id+1
  let A := L.image m
  have sub : A⊆smooth S N := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨odd,v,_,eq⟩ := props q hq
    have dv : m q∣q+1 := eq ▸ dvd_mul_left _ _
    have le := Nat.le_of_dvd (by omega : 0 < q+1) dv
    have mx : q ≤ L.sup id := le_sup (f:=id) hq
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨odd.pos,by dsimp [N]; omega⟩,?_⟩
    intro p hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    exact (data q hq).2.2 p (Nat.prime_of_mem_primeFactors hp) (by rintro rfl; exact odd.not_two_dvd_nat pd) (pd.trans dv)
  have hits d (hd : d∈A) : ∃ r∈R,r.Prime ∧ r∣d := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨r,hr,pr,ne,dv⟩ := hit q hq
    obtain ⟨_,v,_,eq⟩ := props q hq
    rw [eq] at dv
    exact ⟨r,hr,pr,(pr.dvd_mul.mp dv).resolve_left (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))⟩
  have bound := charged (N:=N) (by dsimp [N]; omega) sub hits sb s1 tb
  have tag q (hq : q∈L) : m q∈A := mem_image.mpr ⟨q,hq,rfl⟩
  rw [←sum_fiberwise_of_maps_to tag]
  have per z (hz : z∈A) : (∑ q∈L.filter (fun q => m q=z),(2:ℚ)/(q+1)) ≤ (4/3)*(1/(z:ℚ)) := by
    have zp : 0 < z := (mem_Icc.mp (mem_filter.mp (sub hz)).1).1
    apply by_odd_part _ z zp
    intro q hq
    obtain ⟨hl,eq⟩ := mem_filter.mp hq
    exact ⟨(data q hl).2.1,eq ▸ (props q hl).2⟩
  have up := sum_le_sum per
  rw [←mul_sum] at up
  exact up.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

#print axioms charged
#print axioms terminal
end UnitaryResearch.MarkedSmooth
