import CofactorTwoAdic
/-! The primes responsible for large binary valuations divide k, and a
fixed small odd shift can be used at most twice among the other bases. -/
namespace UnitaryResearch.CofactorEntropy
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 2100000
theorem logs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑p∈high n,Nat.log 2 p)≤Nat.log 2 (cof n) := by
  have inc : high n⊆(cof n).primeFactors := fun _ hp => base hn hp
  have d:=(prod_dvd_prod_of_subset _ _ id inc).trans (Nat.prod_primeFactors_dvd (cof n))
  apply (Nat.le_log_iff_pow_le (by decide) (positive n).ne').mpr
  rw [←prod_pow_eq_pow_sum]
  exact (prod_le_prod' (fun p hp => Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors (inc hp)).ne_zero)).trans (Nat.le_of_dvd (positive n) d)
theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1+n.factorization 2≤Nat.log 2 (cof n)+(high n).card+2*(low n).card := by
  have inc : high n⊆O n := filter_subset ..
  have v1 p (hp : p∈high n) : v n p≤Nat.log 2 p+1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((cost hp).trans (Nat.lt_pow_succ_log_self (by decide) p))
  have v2 p (hp : p∈low n) : v n p≤2 := by
    obtain ⟨ho,out⟩:=mem_sdiff.mp hp
    have none : ¬3≤v n p := fun h => out (mem_filter.mpr ⟨ho,h⟩)
    omega
  have a:=sum_le_sum v1; have b:=sum_le_sum v2
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at a b
  have eq:=sum_sdiff (f:=v n) inc
  change (∑p∈low n,v n p)+(∑p∈high n,v n p)=∑p∈O n,v n p at eq
  have sum : (∑p∈O n,v n p)=1+n.factorization 2 := BinarySlack.balance hn
  have cost':=logs hn
  omega

theorem count_split (T : Finset ℕ) (f : ℕ→ℕ) (m C : ℕ) (cap : (T.filter (fun p => f p< m)).card≤C) :
    m*T.card≤ m*C+∑p∈T,f p := by
  let U:=T.filter (fun p => f p< m)
  have sub : U⊆T := filter_subset ..
  have slim := sum_le_sum (s:=T\U) (f:=fun _ => m) (g:=f) (fun p hp => by
    obtain ⟨t,no⟩:=mem_sdiff.mp hp;exact le_of_not_gt (fun h => no (mem_filter.mpr ⟨t,h⟩)))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at slim
  have val:=sum_sdiff (f:=f) sub;have ct:=card_sdiff_add_card_eq_card sub
  have e:=congrArg (fun z : ℕ => m*z) ct
  have up:=Nat.mul_le_mul_left m cap
  change m*U.card≤ m*C at up
  nlinarith only [slim,val,e,up,Nat.zero_le (∑p∈U,f p)]
theorem high_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (m : ℕ) :
    m*(high n).card≤ m*2^m+Nat.log 2 (cof n) := by
  apply le_trans _ (Nat.add_le_add_left (logs hn) _)
  apply count_split
  apply (card_le_card (t:=range (2^m)) _).trans (card_range _).le
  intro p hp
  have b:=(mem_filter.mp hp).2
  exact mem_range.mpr ((Nat.log_lt_iff_lt_pow (by decide) (Nat.prime_of_mem_primeFactors (base hn (mem_filter.mp hp).1)).ne_zero).mp b)
theorem low_count (n m : ℕ) : m*(low n).card≤ m*(4*2^m)+Nat.log 2 (cof n) := by
  have sub : low n⊆O n := sdiff_subset
  have log:= (sum_le_sum_of_subset_of_nonneg (f:=fun p => Nat.log 2 (oddShift n p)) sub (fun _ _ _ => Nat.zero_le _)).trans (CofactorBits.sumLogs n)
  apply le_trans _ (Nat.add_le_add_left log _)
  apply count_split
  let T:=(low n).filter (fun p => Nat.log 2 (oddShift n p)< m)
  have inc : T⊆O n := (filter_subset ..).trans sub
  have inj : Set.InjOn (X n) (T:Set ℕ) := fun _ a _ b h => ComponentModel.inject (inc a) (inc b) h
  have imageBound : T.image (X n)⊆range (4*2^m) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hz
    obtain ⟨hlo,small⟩:=mem_filter.mp hp
    obtain ⟨ho,out⟩:=mem_sdiff.mp hlo
    have vc : v n p≤2 := by by_contra! z;exact out (mem_filter.mpr ⟨ho,z⟩)
    have oddbound:=(Nat.log_lt_iff_lt_pow (by decide) (shift_pos n p).ne').mp small
    have id:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
    change 2^v n p*oddShift n p=1+X n p at id
    have lim := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) vc) oddbound.le
    exact mem_range.mpr (by norm_num at lim;omega)
  change T.card≤4*2^m
  rw [←Finset.card_image_of_injOn inj]
  exact (card_le_card imageBound).trans (card_range _).le

theorem slope {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (m : ℕ) :
    m*(1+n.factorization 2)≤(m+3)*Nat.log 2 (cof n)+9*m*2^m := by
  have u:=Nat.mul_le_mul_left m (supply hn)
  have a:=high_count hn m;have b:=low_count n m
  nlinarith only [u,a,b]
#print axioms supply
#print axioms slope
end UnitaryResearch.CofactorEntropy
