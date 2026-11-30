import OMAStatements.S_oeis_a053403

namespace PairGrowth
open OMA.S_oeis_a053403
abbrev Point := ℕ × ℕ

def S (p : Point) : Point := (p.2,p.1+p.2)
def D (p : Point) : Point := (p.1,2*p.2)

def layer : ℕ → Finset Point
  | 0 => {(1,2)}
  | k+1 => ((layer k).image S) ∪ ((layer k).image D)

private theorem valid {k : ℕ} {p : Point} (h : p∈layer k) : InP p ∧ 0<p.1 ∧ p.1<p.2 := by
  induction k generalizing p with
  | zero =>
    simp only [layer,Finset.mem_singleton] at h
    subst p
    exact ⟨InP.step InP.base,by decide,by decide⟩
  | succ k ih =>
    rcases Finset.mem_union.mp h with hs|hd
    · obtain ⟨⟨a,b⟩,hg,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hh,ha,hb⟩ := ih hg
      exact ⟨InP.step hh,by exact Nat.lt_trans ha hb,by simp [S]; omega⟩
    · obtain ⟨⟨a,b⟩,hg,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hh,ha,hb⟩ := ih hg
      refine ⟨?_,ha,?_⟩
      · simpa [D,Nat.mul_comm] using (InP.mul hh (InP.step InP.base))
      · change a < 2*b; change a<b at hb; omega

private theorem images_disjoint (k : ℕ) : Disjoint ((layer k).image S) ((layer k).image D) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨c,d⟩,hb,e⟩ := Finset.mem_image.mp hq
  have h := (valid ha).2.2
  have g := (valid hb).2.2
  change a<b at h; change c<d at g
  obtain ⟨ex,ey⟩ := Prod.mk.inj e
  change c=b at ex; change 2*d=a+b at ey; omega

private theorem sinj : Function.Injective S := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h; obtain ⟨e,g⟩ := Prod.mk.inj h
  change b=d at e; change a+b=c+d at g
  apply Prod.ext <;> simp_all
private theorem dinj : Function.Injective D := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h; obtain ⟨e,g⟩ := Prod.mk.inj h
  change a=c at e; change 2*b=2*d at g
  exact Prod.ext e (by omega)

theorem size (k : ℕ) : (layer k).card=2^k := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    rw [layer,Finset.card_union_of_disjoint (images_disjoint k),Finset.card_image_of_injective _ sinj,
      Finset.card_image_of_injective _ dinj,ih,pow_succ]
    omega

def weight (p : Point) := 5*p.1+12*p.2

private theorem averaged (k : ℕ) :
    12 * (∑ p ∈ layer (k+1),weight p) ≤ 41 * (∑ p ∈ layer k,weight p) := by
  rw [layer,Finset.sum_union (images_disjoint k),Finset.sum_image sinj.injOn,Finset.sum_image dinj.injOn,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨a,b⟩ _
  dsimp [weight,S,D]
  omega

theorem growth (k : ℕ) : 12^k*(∑ p ∈ layer k,weight p) ≤ 29*41^k := by
  induction k with
  | zero => simp [layer,weight]
  | succ k ih =>
    calc
      12^(k+1)*_ = 12^k*(12*(∑ p ∈ layer (k+1),weight p)) := by ring
      _ ≤ 12^k*(41*(∑ p ∈ layer k,weight p)) := Nat.mul_le_mul_left _ (averaged k)
      _ = 41*(12^k*(∑ p ∈ layer k,weight p)) := by ring
      _ ≤ 41*(29*41^k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

noncomputable def values (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun n => ∃ p : Point, InP p ∧ (p.1=n ∨ p.2=n)

/-- A power-law lower bound for distinct attained integers. Along X=5·3^j,
there are at least 2^j/√2 distinct positive values up to X. -/
theorem represented_count (j : ℕ) : 4^j ≤ 2*(values (5*3^j)).card^2 := by
  classical
  let L := layer (2*j)
  let X := 5*3^j
  let bad := L.filter fun p => X < p.2
  let good := L \ bad
  have sz : L.card = 4^j := by change (layer (2*j)).card = 4^j; rw [size,pow_mul]; norm_num
  have hpow : (41^2 : ℕ)^j ≤ (3*4*12^2 : ℕ)^j := Nat.pow_le_pow_left (by decide) j
  have hrad : 41^(2*j) ≤ 3^j*4^j*12^(2*j) := by simpa only [pow_mul,mul_pow] using hpow
  have total : (∑ p ∈ L,weight p) ≤ 29*(3^j*4^j) := by
    apply Nat.le_of_mul_le_mul_left (c:=12^(2*j)) _ (by positivity)
    calc 12^(2*j)*_ ≤ 29*41^(2*j) := growth _
         _ ≤ 29*(3^j*4^j*12^(2*j)) := Nat.mul_le_mul_left _ hrad
         _ = _ := by ring
  have sub : bad ⊆ L := Finset.filter_subset _ _
  have cost : (60*3^j)*bad.card ≤ ∑ p ∈ L,weight p := by
    calc (60*3^j)*bad.card = ∑ _p ∈ bad,60*3^j := by simp [Nat.mul_comm]
         _ ≤ ∑ p ∈ bad,weight p := by
           apply Finset.sum_le_sum
           intro p hp
           have big := (Finset.mem_filter.mp hp).2
           change 5*3^j < p.2 at big
           unfold weight
           omega
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have half : 2*bad.card ≤ 4^j := by
    apply Nat.le_of_mul_le_mul_left (c:=30*3^j) _ (by positivity)
    calc (30*3^j)*(2*bad.card) = (60*3^j)*bad.card := by ring
         _ ≤ 29*(3^j*4^j) := cost.trans total
         _ ≤ _ := by nlinarith only [show 0 ≤ 3^j*4^j by positivity]
  have hgood := Finset.card_sdiff_add_card_eq_card sub
  change good.card+bad.card = L.card at hgood
  have many : 4^j ≤ 2*good.card := by omega
  have inside : good ⊆ (values X) ×ˢ (values X) := by
    intro p hp
    obtain ⟨hL,hn⟩ := Finset.mem_sdiff.mp hp
    have up : p.2≤X := by
      by_contra! b
      exact hn (Finset.mem_filter.mpr ⟨hL,b⟩)
    obtain ⟨H,_,lt⟩ := valid hL
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,H,Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,H,Or.inr rfl⟩
  have cap := Finset.card_le_card inside
  rw [Finset.card_product] at cap
  simpa [pow_two,X] using many.trans (Nat.mul_le_mul_left 2 cap)

end PairGrowth
#print axioms PairGrowth.represented_count
