import OMAStatements.S_oeis_a175931
import Mathlib.Tactic

namespace TwinCounts
open OMA.S_oeis_a175931 Finset

def Center (u : ℕ) : Prop := 1 ≤ u ∧ (6*u-1).Prime ∧ (6*u+1).Prime
instance (u : ℕ) : Decidable (Center u) := by unfold Center; infer_instance

private theorem small_prime_dvd {q : ℕ} (hq : q.Prime) {p : ℕ} (hp : p ≠ 1) (h : p ∣ q) : q = p :=
  ((Nat.dvd_prime hq).mp h |>.resolve_left hp).symm

private theorem classify_pair {p : ℕ} (hp : p.Prime) (hq : (p+2).Prime) :
    p = 3 ∨ ∃ u, Center u ∧ p = 6*u-1 := by
  by_cases he : p = 3
  · exact Or.inl he
  right
  have h₁ : ¬ 2 ∣ p := by
    intro h
    have := small_prime_dvd hp (by decide : 2≠1) h
    subst p
    exact (by decide : ¬ Nat.Prime (2+2)) hq
  have h₂ : ¬ 3 ∣ p := fun h => he (small_prime_dvd hp (by decide) h)
  have h₃ : ¬ 3 ∣ p+2 := by
    intro h
    have := small_prime_dvd hq (by decide : 3≠1) h
    have := hp.two_le
    omega
  have hh : p % 6 = 5 := by
    have eq := Nat.mod_add_div p 6
    have bound := Nat.mod_lt p (by decide : 0 < 6)
    interval_cases h : p%6 <;> omega
  refine ⟨p/6+1,⟨by omega,?_,?_⟩,by omega⟩
  · convert hp using 1 <;> omega
  · convert hq using 1 <;> omega

private theorem classify {p : ℕ} (hp : IsTwinPrimeMember p) :
    p=3 ∨ ∃ u, Center u ∧ (p=6*u-1 ∨ p=6*u+1) := by
  obtain ⟨hp,h|⟨h₂,h⟩⟩ := hp
  · rcases classify_pair hp h with he|⟨u,hu,e⟩
    · exact Or.inl he
    · exact Or.inr ⟨u,hu,Or.inl e⟩
  · have hp' : (p-2+2).Prime := by simpa [Nat.sub_add_cancel h₂] using hp
    rcases classify_pair h hp' with he|⟨u,hu,e⟩
    · exact Or.inr ⟨1,by decide,Or.inl (by omega)⟩
    · have := hu.1
      exact Or.inr ⟨u,hu,Or.inr (by omega)⟩

private theorem lower_member {u : ℕ} (hu : Center u) : IsTwinPrimeMember (6*u-1) := by
  refine ⟨hu.2.1,Or.inl ?_⟩
  have := hu.1
  convert hu.2.2 using 1 <;> omega

private theorem upper_member {u : ℕ} (hu : Center u) : IsTwinPrimeMember (6*u+1) := by
  refine ⟨hu.2.2,Or.inr ⟨by have := hu.1; omega,?_⟩⟩
  have := hu.1
  convert hu.2.1 using 1 <;> omega

def parts (n : ℕ) : Finset ℕ := (range (n+1)).filter fun p =>
  (p.Prime ∧ ((p+2).Prime ∨ (2≤p ∧ (p-2).Prime))) ∧
  ((2*n-p).Prime ∧ ((2*n-p+2).Prime ∨ (2≤2*n-p ∧ (2*n-p-2).Prime)))

private lemma mem_parts {n p : ℕ} : p ∈ parts n ↔
    p ≤ n ∧ IsTwinPrimeMember p ∧ IsTwinPrimeMember (2*n-p) := by
  simp [parts,IsTwinPrimeMember,Nat.lt_succ_iff]

private lemma parts_card (n : ℕ) : A129363 n = (parts n).card := by
  classical
  unfold A129363 parts IsTwinPrimeMember
  congr

def pairs (m : ℕ) : Finset ℕ := (range (m+1)).filter fun u =>
  2*u ≤ m ∧ Center u ∧ Center (m-u)

def strict (m : ℕ) : Finset ℕ := (pairs m).filter fun u => 2*u < m

private lemma mem_pairs {m u : ℕ} :
    u ∈ pairs m ↔ 2*u ≤ m ∧ Center u ∧ Center (m-u) := by
  simp only [pairs, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by have := h.1; omega,h⟩⟩

private lemma mem_strict {m u : ℕ} :
    u ∈ strict m ↔ 2*u < m ∧ Center u ∧ Center (m-u) := by
  simp only [strict, mem_filter, mem_pairs]
  constructor
  · rintro ⟨⟨_,ha,hb⟩,h⟩
    exact ⟨h,ha,hb⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨⟨h.le,ha,hb⟩,h⟩

private lemma three : IsTwinPrimeMember 3 := by unfold IsTwinPrimeMember; decide +kernel

-- The three residue classes

private lemma minus_parts (m : ℕ) (hm : 2 ≤ m) :
    parts (3*m-1) = ((pairs m).image fun u => 6*u-1) ∪ (if Center (m-1) then {3} else ∅) := by
  ext p
  rw [mem_parts,mem_union]
  constructor
  · rintro ⟨hle,hp,hq⟩
    let q := 2*(3*m-1)-p
    change IsTwinPrimeMember q at hq
    have he : p+q=2*(3*m-1) := by dsimp [q]; omega
    have hpq : p ≤ q := by omega
    rcases classify hp with hp|⟨u,hu,eu⟩
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hv₀ := hv.1
        have heq : v=m-1 := by rcases ev with ev|ev <;> omega
        subst v
        right
        simpa [hv] using hp
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hu₀ := hu.1
        have hv₀ := hv.1
        rcases eu with eu|eu <;> rcases ev with ev|ev
        · left
          apply mem_image.mpr
          refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
          convert hv using 1 <;> omega
        · omega
        · omega
        · omega
  · rintro (hp|hp)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
      have hu₀ := hu.1
      have hv₀ := hv.1
      refine ⟨by omega,lower_member hu,?_⟩
      convert lower_member hv using 1 <;> omega
    · by_cases hc : Center (m-1)
      · simp [hc] at hp
        subst p
        refine ⟨by omega,three,?_⟩
        convert upper_member hc using 1 <;> omega
      · simp [hc] at hp

private lemma middle_parts (m : ℕ) (hm : 2 ≤ m) :
    parts (3*m) = ((pairs m).image fun u => 6*u-1) ∪ ((strict m).image fun u => 6*u+1) := by
  ext p
  rw [mem_parts,mem_union]
  constructor
  · rintro ⟨hle,hp,hq⟩
    let q := 2*(3*m)-p
    change IsTwinPrimeMember q at hq
    have he : p+q=2*(3*m) := by dsimp [q]; omega
    have hpq : p ≤ q := by omega
    rcases classify hp with hp|⟨u,hu,eu⟩
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hv₀ := hv.1
        rcases ev with ev|ev <;> omega
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hu₀ := hu.1
        have hv₀ := hv.1
        rcases eu with eu|eu <;> rcases ev with ev|ev
        · omega
        · left
          apply mem_image.mpr
          refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
          convert hv using 1 <;> omega
        · right
          apply mem_image.mpr
          refine ⟨u,mem_strict.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
          convert hv using 1 <;> omega
        · omega
  · rintro (hp|hp)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
      have hu₀ := hu.1
      have hv₀ := hv.1
      refine ⟨by omega,lower_member hu,?_⟩
      convert upper_member hv using 1 <;> omega
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨h,hu,hv⟩ := mem_strict.mp hu
      have hu₀ := hu.1
      have hv₀ := hv.1
      refine ⟨by omega,upper_member hu,?_⟩
      convert lower_member hv using 1 <;> omega

private lemma plus_parts (m : ℕ) (hm : 2 ≤ m) :
    parts (3*m+1) = ((pairs m).image fun u => 6*u+1) ∪ (if Center (m) then {3} else ∅) := by
  ext p
  rw [mem_parts,mem_union]
  constructor
  · rintro ⟨hle,hp,hq⟩
    let q := 2*(3*m+1)-p
    change IsTwinPrimeMember q at hq
    have he : p+q=2*(3*m+1) := by dsimp [q]; omega
    have hpq : p ≤ q := by omega
    rcases classify hp with hp|⟨u,hu,eu⟩
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hv₀ := hv.1
        have heq : v=m := by rcases ev with ev|ev <;> omega
        subst v
        right
        simpa [hv] using hp
    · rcases classify hq with hq|⟨v,hv,ev⟩
      · omega
      · have hu₀ := hu.1
        have hv₀ := hv.1
        rcases eu with eu|eu <;> rcases ev with ev|ev
        · omega
        · omega
        · omega
        · left
          apply mem_image.mpr
          refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
          convert hv using 1 <;> omega
  · rintro (hp|hp)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
      have hu₀ := hu.1
      have hv₀ := hv.1
      refine ⟨by omega,upper_member hu,?_⟩
      convert upper_member hv using 1 <;> omega
    · by_cases hc : Center (m)
      · simp [hc] at hp
        subst p
        refine ⟨by omega,three,?_⟩
        convert lower_member hc using 1 <;> omega
      · simp [hc] at hp

private theorem imLow (f : Finset ℕ) : (f.image fun u => 6*u-1).card = f.card :=
  card_image_of_injOn (by intro a ha b hb h; dsimp at h; omega)
private theorem imHigh (f : Finset ℕ) : (f.image fun u => 6*u+1).card = f.card :=
  card_image_of_injOn (by intro a ha b hb h; dsimp at h; omega)

theorem leftCount (m : ℕ) (hm : 2 ≤ m) :
    A129363 (3*m-1) = (pairs m).card + (if Center (m-1) then 1 else 0) := by
  rw [parts_card,minus_parts m hm,card_union_of_disjoint,imLow]
  · split <;> simp_all
  · apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    split at h <;> simp_all <;> omega

theorem centerCount (m : ℕ) (hm : 2 ≤ m) :
    A129363 (3*m) = (pairs m).card + (strict m).card := by
  rw [parts_card,middle_parts m hm,card_union_of_disjoint,imLow,imHigh]
  apply Finset.disjoint_left.mpr
  intro x hx h
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,hv⟩ := mem_image.mp h
  omega

theorem rightCount (m : ℕ) (hm : 2 ≤ m) :
    A129363 (3*m+1) = (pairs m).card + (if Center m then 1 else 0) := by
  rw [parts_card,plus_parts m hm,card_union_of_disjoint,imHigh]
  · split <;> simp_all
  · apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    split at h <;> simp_all <;> omega

theorem dominates (m : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ (strict m).card) :
    A129363 (3*m-1) < A129363 (3*m) ∧ A129363 (3*m+1) < A129363 (3*m) := by
  rw [leftCount m hm,centerCount m hm,rightCount m hm]
  split <;> split <;> omega

theorem no_plateau (m : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ (strict m).card)
    (n : ℕ) (hl : 3*m-1 ≤ n) (hu : n ≤ 3*m+1) : n ∉ S := by
  obtain ⟨a,b⟩ := dominates m hm hr
  rintro ⟨_,h,k⟩
  rcases (by omega : n = 3*m-1 ∨ n = 3*m ∨ n = 3*m+1) with e|e|e
  · have t : n+1=3*m := by omega
    rw [t,e] at k
    omega
  · subst n
    omega
  · have t : n-1=3*m := by omega
    rw [t,e] at h
    omega

/-- The proposed list forces all large integers to be centers or sums of two centers. -/
theorem weakBasis (h : type_of% @OMA.S_oeis_a175931.main) (m : ℕ) (hm : 701 < m) :
    Center m ∨ ∃ u v, Center u ∧ Center v ∧ u+v=m := by
  by_contra! hn
  have hp : pairs m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hle,ha,hb⟩ := mem_pairs.mp hu
    exact hn.2 u (m-u) ha hb (by omega)
  have hs : strict m = ∅ := by simp [strict,hp]
  have prev : ¬ Center (m-1) := by
    intro h'
    exact hn.2 1 (m-1) (by decide) h' (by omega)
  have hm₂ : 2 ≤ m := by omega
  have bad : 3*m ∈ S := by
    refine ⟨by omega,?_,?_⟩
    · simp [leftCount m hm₂,centerCount m hm₂,hp,hs,prev]
    · simp [rightCount m hm₂,centerCount m hm₂,hp,hs,hn.1]
  rw [h] at bad
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at bad
  omega

/-- A quantitative counting obstruction in the same center coordinates. -/
theorem abundance (h : type_of% @OMA.S_oeis_a175931.main) (X : ℕ) :
    X+1 ≤ 702 + (1+((range (X+1)).filter Center).card)^2 := by
  let a := insert 0 ((range (X+1)).filter Center)
  have incl : range (X+1) ⊆ range 702 ∪ ((a ×ˢ a).image fun v => v.1 + v.2) := by
    intro m hm
    have hx := mem_range.mp hm
    by_cases hsmall : m < 702
    · exact mem_union_left _ (mem_range.mpr hsmall)
    apply mem_union_right
    rcases weakBasis h m (by omega) with hc|⟨u,v,hu,hv,e⟩
    · exact mem_image.mpr ⟨(0,m),mem_product.mpr ⟨mem_insert_self _ _,
        mem_insert_of_mem (mem_filter.mpr ⟨hm,hc⟩)⟩,by simp⟩
    · exact mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩),
         mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩)⟩,e⟩
  have h₁ := (card_le_card incl).trans (card_union_le _ _)
  have h₂ : ((a ×ˢ a).image fun v => v.1+v.2).card ≤ (a ×ˢ a).card := card_image_le
  have h₃ : a.card ≤ ((range (X+1)).filter Center).card+1 := card_insert_le ..
  simp only [card_range,card_product] at h₁ h₂
  have h₄ := Nat.mul_le_mul h₃ h₃
  nlinarith

end TwinCounts
#print axioms TwinCounts.no_plateau
#print axioms TwinCounts.abundance
