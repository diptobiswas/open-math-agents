import CofactorWindow
namespace UnitaryResearch.CofactorWindowBound
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorWindow
set_option maxHeartbeats 1900000
def window (B F : Finset ℕ) (r : ℕ) : Finset ℕ :=
  ((B.image (fun d => 2*d-1))∪(B.image (fun d => 4*d-1))).filter (fun x =>
    3≤x ∧ IsPrimePow x ∧ x.minFac∉F ∧ (2^120%x.minFac=1%x.minFac → x.minFac∣2^r+1))
def gain (n : ℕ) (T : Finset ℕ) : ℚ := ∏p∈T,ratio (X n p)
theorem nonneg (n : ℕ) (T : Finset ℕ) : 0≤gain n T := prod_nonneg (fun p _ => by unfold ratio;positivity)
theorem periodic {a p : ℕ} (dv : p∣2^a+1) (period : 2^120%p=1%p) : p∣2^(a%120)+1 := by
  have z:=((show Nat.ModEq p (2^120) 1 from period).pow (a/120)).mul (Nat.ModEq.refl (2^(a%120)))
  rw [←pow_mul,←pow_add,show 120*(a/120)+a%120=a by omega,one_pow,one_mul] at z
  exact ((z.add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl p)).mp dv

theorem bound {n : ℕ} {B F : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ag : 8≤n.factorization 2) (inc : F⊆(cof n).primeFactors)
    (bd : ∀d∈B,d∣(∏p∈F,p)^4) :
    2*(1-(3/4:ℚ)*((∏q∈(cof n).primeFactors,CofactorEuler.factor q)-∑d∈B,weight d))≤
      (257/256:ℚ)*gain n (cof n).primeFactors*(∏x∈window B F (n.factorization 2%120),ratio x) := by
  let S:=(cof n).primeFactors
  let U:=O n\S
  let A:=U.filter (fun p => oddShift n p∈B)
  let T:=U\A
  have so : S⊆O n := fun p hp => CofactorPairModel.base hn hp
  have uo : U⊆O n := sdiff_subset
  have au : A⊆U := filter_subset ..
  have tu : T⊆U := sdiff_subset
  have seen p (hp : p∈A) : X n p∈window B F (n.factorization 2%120) := by
    obtain ⟨hu,hd⟩:=mem_filter.mp hp
    obtain ⟨op,skip⟩:=mem_sdiff.mp hu
    obtain ⟨dv,hx⟩:=outside hn op skip
    have data:=component (mem_image.mpr ⟨p,op,rfl⟩)
    apply mem_filter.mpr
    refine ⟨?_,data.2.2,data.2.1,?_,?_⟩
    · apply mem_union.mpr
      rcases hx with h|h
      · exact Or.inl (mem_image.mpr ⟨_,hd,by omega⟩)
      · exact Or.inr (mem_image.mpr ⟨_,hd,by omega⟩)
    · rw [value_min (mem_of_mem_erase op)];exact fun yes => skip (inc yes)
    · rw [value_min (mem_of_mem_erase op)];exact periodic dv
  have subA : A.image (X n)⊆window B F (n.factorization 2%120) := by
    intro x hx;obtain ⟨p,hp,rfl⟩:=mem_image.mp hx;exact seen p hp
  have near : gain n A≤∏x∈window B F (n.factorization 2%120),ratio x := by
    unfold gain;rw [←prod_image (ComponentModel.inject.mono (au.trans uo))]
    apply prod_le_prod_of_subset_of_one_le subA
    · intro x _;unfold ratio;positivity
    · intro x _ _;unfold ratio; exact le_add_of_nonneg_right (by positivity)
  have prim : (∏p∈F,p)∣cof n := (prod_dvd_prod_of_subset _ _ id inc).trans (Nat.prod_primeFactors_dvd _)
  have kp:=positive n
  have tt:=tail hn (tu.trans uo) (fun p h => (mem_sdiff.mp (tu h)).2)
    (fun p h yes => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨tu h,yes⟩))
    (M:=(cof n)^4) (B:=B) (fun d hd => Nat.mem_divisors.mpr ⟨(bd d hd).trans (pow_dvd_pow_of_dvd prim 4),by positivity⟩)
    (dvd_pow_self _ (by decide : 4≠0)) (by positivity)
  rw [Nat.primeFactors_pow _ (by decide : 4≠0)] at tt
  have lim:=complement_product (tu.trans uo)
  change _*gain n T≤1 at lim
  have fin:=mul_le_mul_of_nonneg_right (sub_le_sub_left tt 1) (nonneg n T)
  let b : ℚ:=1+1/(2:ℚ)^n.factorization 2
  have bp : 0≤b := by dsimp [b];positivity
  have bec : b≤257/256 := by
    have l:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ag
    norm_num at l
    dsimp [b];apply (show (1:ℚ)+1/256=257/256 by norm_num) ▸ add_le_add_right (one_div_le_one_div_of_le (by norm_num) l) 1
  have bal:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have eq : b*gain n (O n)=2 := by simpa only [b,gain,ratio,O,X,Nat.cast_pow] using bal
  have e1 : gain n U*gain n S=gain n (O n) := prod_sdiff (f:=fun p => ratio (X n p)) so
  have e2 : gain n T*gain n A=gain n U := prod_sdiff (f:=fun p => ratio (X n p)) au
  have st : 2=(b*gain n S*gain n A)*gain n T := by rw [←eq,←e1,←e2];ring
  have pref:=mul_le_mul_of_nonneg_left (fin.trans lim) (mul_nonneg (mul_nonneg bp (nonneg n S)) (nonneg n A))
  have upp:=mul_le_mul (mul_le_mul_of_nonneg_right bec (nonneg n S)) near (nonneg n A) (mul_nonneg (by norm_num) (nonneg n S))
  change _≤(257/256:ℚ)*gain n S*_
  calc _=(b*gain n S*gain n A)*((1-(3/4:ℚ)*((∏q∈S,CofactorEuler.factor q)-∑d∈B,weight d))*gain n T) := by rw [st];ring
       _≤_ := by simpa only [mul_one] using pref.trans (by simpa only [mul_one] using upp)
#print axioms bound
end UnitaryResearch.CofactorWindowBound
