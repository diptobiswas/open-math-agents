import CofactorTernaryThree
/-! Bound the product of the components outside a finite denominator table.
Every base outside the cofactor divides the same binary numerator, and
its shifted power equals twice or four times a divisor of the cofactor. -/
namespace UnitaryResearch.CofactorWindow
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 1500000
def ratio (x : ℕ) : ℚ := 1+1/(x:ℚ)
def weight (x : ℕ) : ℚ := 1/(x:ℚ)
theorem scale {n p : ℕ} (hp : p∈O n) : 2^v n p≤p+1 := by
  by_cases hi : 3≤v n p
  · exact cost (mem_filter.mpr ⟨hp,hi⟩)
  · have z:=Nat.pow_le_pow_right (by decide : 0<2) (show v n p≤2 by omega)
    have :=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).two_le
    have :=ne_of_mem_erase hp
    omega
theorem outside {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈O n)
    (out : p∉(cof n).primeFactors) :
    p∣2^n.factorization 2+1 ∧ (1+X n p=2*oddShift n p ∨ 1+X n p=4*oddShift n p) := by
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase hp)
  have d:=(dvd_pow_self p (by omega : n.factorization p≠0)).trans (dvd_prod_of_mem (X n) hp)
  rw [decomposition hn] at d
  refine ⟨(pp.dvd_mul.mp d).resolve_right (fun dv => out (Nat.mem_primeFactors.mpr ⟨pp,dv,(positive n).ne'⟩)),?_⟩
  have lo : 0<v n p := Nat.prime_two.factorization_pos_of_dvd (by positivity) (by
    obtain ⟨t,ht⟩ : Odd (p^n.factorization p) := (pp.odd_of_ne_two (ne_of_mem_erase hp)).pow
    change 2∣1+p^_;omega)
  have hi : v n p≤2 := by by_contra! h;exact out (base hn (mem_filter.mpr ⟨hp,h⟩))
  have eq:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^v n p*oddShift n p=1+X n p at eq
  rcases (show v n p=1 ∨ v n p=2 by omega) with h|h <;> rw [h] at eq <;> omega

theorem ray {n h : ℕ} {T D : Finset ℕ} (sub : T⊆O n)
    (eq : ∀ p∈T,1+X n p=h*oddShift n p) (inc : ∀ p∈T,oddShift n p∈D) :
    ∑p∈T,weight (1+X n p)≤(1/(h:ℚ))*∑d∈D,weight d := by
  have inj : Set.InjOn (oddShift n) (T:Set ℕ) := by
    intro p hp q hq e;apply ComponentModel.inject (sub hp) (sub hq)
    have i:=eq p hp;rw [e,←eq q hq] at i;omega
  have re p (hp : p∈T) : weight (1+X n p)=(1/(h:ℚ))*weight (oddShift n p) := by
    rw [eq p hp];simp [weight,mul_inv_rev,mul_comm]
  rw [sum_congr rfl re,←mul_sum,←sum_image inj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx;obtain ⟨p,hp,rfl⟩:=mem_image.mp hx;exact inc p hp
  · intro x _ _;unfold weight;positivity

theorem tail {n : ℕ} {T B : Finset ℕ} {M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : T⊆O n) (out : ∀ p∈T,p∉(cof n).primeFactors)
    (skip : ∀ p∈T,oddShift n p∉B) (bm : B⊆M.divisors) (cm : cof n∣M) (mp : 0<M) :
    ∑p∈T,weight (1+X n p)≤(3/4:ℚ)*((∏q∈M.primeFactors,CofactorEuler.factor q)-∑d∈B,weight d) := by
  let D:=M.divisors\B
  have inc p (hp : p∈T) : oddShift n p∈D := mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem (oddShift n) (sub hp)).trans cm,mp.ne'⟩,skip p hp⟩
  let pred (p : ℕ):=1+X n p=2*oddShift n p
  let A:=T.filter pred
  let C:=T.filter (fun p => ¬pred p)
  have ci : C⊆T:=filter_subset ..
  have ai : A⊆T:=filter_subset ..
  have a:=ray (h:=2) (ai.trans sub) (fun _ h => (mem_filter.mp h).2) (fun p h => inc p (ai h))
  have c:=ray (h:=4) (ci.trans sub) (fun p h => ((outside hn (sub (ci h)) (out p (ci h))).2).resolve_left (mem_filter.mp h).2) (fun p h => inc p (ci h))
  have join:=sum_filter_add_sum_filter_not T pred (fun p => weight (1+X n p))
  have diff:=sum_sdiff (f:=weight) bm
  change (∑d∈D,weight d)+_= _ at diff
  have eu:=CofactorEuler.bound mp
  change (∑d∈M.divisors,weight d)≤_ at eu
  change (∑p∈A,_)+(∑p∈C,_)=_ at join
  norm_num only [Nat.cast_ofNat] at a c
  linarith only [a,c,join,diff,eu]

theorem complement_product {n : ℕ} {T : Finset ℕ} (sub : T⊆O n) :
    (1-∑p∈T,weight (1+X n p))*(∏p∈T,ratio (X n p))≤1 := by
  have xp p (hp : p∈T) : (0:ℚ)<X n p := by exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (sub hp))).pos (n.factorization p)
  have lim:=CofactorDivisorMass.complement T (fun p => weight (1+X n p)) (fun p hp => by
    unfold weight;push_cast;constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr;linarith [xp p hp])
  have mult:=mul_le_mul_of_nonneg_right lim (show 0≤∏p∈T,ratio (X n p) by apply prod_nonneg;intro p _;unfold ratio;positivity)
  apply mult.trans;rw [←prod_mul_distrib];apply le_of_eq;apply prod_eq_one
  intro p hp;unfold weight ratio;push_cast
  field_simp [(xp p hp).ne',(by positivity : (1+(X n p:ℚ))≠0)] <;> ring
#print axioms tail
#print axioms complement_product
end UnitaryResearch.CofactorWindow
