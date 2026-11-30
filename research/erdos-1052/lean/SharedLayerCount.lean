import BinarySharedLayers
/-! Each bad prime-power divisor of the binary exponent has a distinct recipient.
Internal recipients cannot include the smallest bad prime divisor. -/
namespace UnitaryResearch.SharedLayerCount
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
set_option maxHeartbeats 1600000

def bad (a : ℕ) := a.primeFactors.filter (fun r => r%3=2)
def binaryShared (n a : ℕ) := (shared n).filter (fun p => p%3=2 ∧ p∣2^a+1)

theorem count {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a) (od : Odd a)
    (out : 3∉shared n) (live : (bad a).Nonempty) :
    (∑ r∈bad a,a.factorization r)+1 ≤ (bad a).card+(binaryShared n a).card := by
  classical
  let R := bad a
  let E := R.erase (R.min' live)
  let Z := E∪binaryShared n a
  let D := R.sigma (fun r => Icc 1 (a.factorization r))
  have data {x : Σ (_ : ℕ),ℕ} (hx : x∈D) : x.1.Prime ∧ x.1%3=2 ∧ 0<x.2 ∧ x.1^x.2∣a := by
    obtain ⟨r,j⟩ := mem_sigma.mp hx
    obtain ⟨rf,rm⟩ := mem_filter.mp r
    have pr := Nat.prime_of_mem_primeFactors rf
    exact ⟨pr,rm,(mem_Icc.mp j).1,(pr.pow_dvd_iff_le_factorization od.pos.ne').mpr (mem_Icc.mp j).2⟩
  have supply (x : Σ (_ : ℕ),ℕ) (mem : x∈D) : ∃ p∈Z,orderOf (-(2:ZMod p))=x.1^x.2 := by
    obtain ⟨pr,rm,j,d⟩ := data mem
    obtain ⟨p,pp,pm,big,pd,ord,alt⟩ := BinarySharedLayers.alternative hn ea od out pr rm j d
    refine ⟨p,?_,ord⟩
    rcases alt with pa|ps
    · apply mem_union_left
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pa,od.pos.ne'⟩,pm⟩⟩
      have low := min'_le R x.1 (mem_sigma.mp mem).1
      have ge := Nat.le_self_pow j.ne' x.1
      omega
    · exact mem_union_right _ (mem_filter.mpr ⟨ps,pm,pd⟩)
  let f (x : Σ (_ : ℕ),ℕ) := if h : x∈D then (supply x h).choose else 0
  have hfun (x) (hx : x∈D) : f x∈Z ∧ orderOf (-(2:ZMod (f x)))=x.1^x.2 := by
    have same : f x=(supply x hx).choose := by simp only [f,dif_pos hx]
    rw [same]
    exact (supply x hx).choose_spec
  have inj : Set.InjOn f D := by
    rintro ⟨r,i⟩ hx ⟨s,j⟩ hy eq
    have a := (hfun _ hx).2
    rw [eq,(hfun _ hy).2] at a
    change s^j=r^i at a
    have rp := (data hx).1
    have sp := (data hy).1
    have d : r∣s^j := a ▸ dvd_pow_self r (data hx).2.2.1.ne'
    have equal : r=s := (Nat.prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow d)
    subst s
    have exp : j=i := (pow_right_injective₀ rp.pos rp.ne_one) a
    subst j
    rfl
  have cards := Finset.card_le_card_of_injOn f (fun x hx => (hfun x hx).1) inj
  have upper : Z.card≤E.card+(binaryShared n a).card := card_union_le ..
  have size : D.card=∑ r∈R,a.factorization r := by simp [D,card_sigma,Nat.card_Icc]
  have one : E.card+1=R.card := card_erase_add_one (min'_mem R live)
  rw [size] at cards
  change (∑ r∈R,a.factorization r)+1≤R.card+_
  omega

theorem five_mod_six {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ea : n.factorization 2=a)
    (od : Odd a) (sole : shared n={5}) {p : ℕ} (pf : p∈a.primeFactors) : p%6=1 := by
  have no := BinarySharedLayers.five_factors hn ea od sole pf
  have dv := Nat.dvd_of_mem_primeFactors pf
  have pr := Nat.prime_of_mem_primeFactors pf
  have po := Nat.odd_iff.mp (od.of_dvd_nat dv)
  have out : 3∉shared n := by simp [sole]
  have e := OddNine.exponent hn (ea ▸ od) out
  have one : n.factorization 3<2 := by
    by_contra! large
    have two := OddNine.two_shared hn (ea ▸ od) large out
    simp [sole] at two
  have not3 : ¬3∣a := by
    intro three
    have nine : 9∣2^a+1 := BinaryLayers.seed_lift od three (by decide : 9∣2^3+1)
    have lb := (Nat.prime_three.pow_dvd_iff_le_factorization (n:=2^a+1) (by positivity) (k:=2)).mp nine
    rw [ea,add_comm] at e
    omega
  have rem : p%3≠0 := fun h => not3 ((Nat.dvd_of_mod_eq_zero h).trans dv)
  omega

#print axioms count
#print axioms five_mod_six
end UnitaryResearch.SharedLayerCount
