import CofactorLogDemand
/-! Seven cofactor primes cannot supply a unitary perfect number coprime
to three. Bounds on the divisor sum use the parity-specific shifts. -/
namespace UnitaryResearch.CofactorEight
open UnitaryResearch.CofactorLogDemand
open Nat Finset UnitaryResearch.CofactorBalance UnitaryResearch.CofactorEuler UnitaryResearch.CofactorDivisorMass
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
def first : Finset ℕ:={5,7,11,13,17,19,23}
private theorem table : ∀ B∈first.powerset,B.card≤6 →
    factor 401*(factor 29^(6-B.card)*∏p∈B,factor p)<7/4+squareDiscount B := by
  decide +kernel

theorem far {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) (few : (cof n).primeFactors.card≤7) :
    ∃ q∈(cof n).primeFactors,401≤q := by
  by_contra! all
  have cap:=CofactorLarge.number hn (by decide : 3≤400) (fun p hp => by have :=all p hp;omega)
  have big:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.simple_prime_lower_bound hn no3
  have inc : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))⊆n.primeFactors := (filter_subset ..).trans (erase_subset ..)
  have :=card_le_card inc
  omega
theorem eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n) :
    8≤(cof n).primeFactors.card := by
  by_contra! few
  let S:=(cof n).primeFactors
  obtain ⟨q,hq,high⟩:=far hn no3 (by omega)
  let R:=S.erase q
  let B:=R∩first
  let U:=R\B
  have pbound:=fiber_bound hn no3
  have fbound:=CofactorEuler.bound (positive n)
  have rb : R.card≤6 := by have c:=card_erase_add_one hq;change R.card+1=(cof n).primeFactors.card at c;omega
  have sub : B⊆R := inter_subset_left
  have both : B⊆first := inter_subset_right
  have subS : B⊆S := sub.trans (erase_subset ..)
  have bc: B.card≤6 := (card_le_card sub).trans rb
  have uh : U.card≤6-B.card := by have eq:=card_sdiff_add_card_eq_card sub;change U.card+B.card=R.card at eq;omega
  have discountBound:=square_bound (positive n) subS
  have regular p (hp : p∈S) := Nat.prime_of_mem_primeFactors hp
  have pg p (hp : p∈U) : 29≤p := by
    obtain ⟨hr,out⟩:=mem_sdiff.mp hp
    have h:=mem_of_mem_erase hr
    have p2:=ne_of_mem_erase (CofactorPairModel.base hn h)
    have p3 : p≠3 := fun eq => no3 (eq ▸ (Nat.dvd_of_mem_primeFactors h).trans (CofactorPairModel.cof_dvd hn))
    have pp:=regular p h
    have skip : p∉first := fun m => out (mem_inter.mpr ⟨hr,m⟩)
    by_contra! small
    interval_cases p <;> first | contradiction | exact skip (by decide +kernel) | exact (by decide +kernel : ¬ Nat.Prime _) pp
  have ub : (∏p∈U,factor p)≤factor 29^(6-B.card) := by
    calc
      _≤∏p∈U,factor 29 := by
        apply prod_le_prod
        · intro p hp; unfold factor;have val:=pg p hp; apply div_nonneg (by positivity); exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
        · intro p hp;exact decreasing (by decide) (pg p hp)
      _=_^U.card := prod_const _
      _≤_ := pow_le_pow_right₀ (by norm_num [factor]) uh
  have bpos : 0≤∏p∈B,factor p := prod_nonneg (fun p hp => by
    unfold factor;have lo:=(regular p (subS hp)).two_le;apply div_nonneg (by positivity);exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))
  have rpos : 0≤∏p∈R,factor p := prod_nonneg (fun p hp => by
    unfold factor;have lo:=(regular p (mem_of_mem_erase hp)).two_le;apply div_nonneg (by positivity);exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))
  have rlim := mul_le_mul_of_nonneg_right ub bpos
  have eq := prod_sdiff (f:=factor) sub
  change (∏p∈U,factor p)*(∏p∈B,factor p)=∏p∈R,factor p at eq
  rw [eq] at rlim
  have total:=mul_le_mul (decreasing (by decide) high) rlim rpos (by norm_num [factor])
  have all:=mul_prod_erase S factor hq
  change factor q*(∏p∈R,factor p)=∏p∈S,factor p at all
  rw [all] at total
  have cert:=table B (mem_powerset.mpr both) bc
  change _≤∏p∈S,factor p at fbound
  linarith only [pbound,fbound,discountBound,total,cert]
#print axioms eight
end UnitaryResearch.CofactorEight
