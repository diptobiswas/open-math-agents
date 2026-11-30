import Mathlib

namespace VPentominoQuadrant

def phase (period t : ℕ) : ℕ := if t < 5 then t else 5 + (t - 5) % period

def key (r c o : ℕ) : ℕ :=
  if r ≤ c then (phase 5 r * 11 + phase 6 (c-r)) * 4 + o
  else ((10 + phase 5 c) * 11 + phase 6 (r-c)) * 4 + o

def mask : ℕ := 0x2008002000040020040000100400100000000000000000000000000800200800008004008001004001004000000000040000000000008004008000040020040080200100200200000000004000000000000800400800008002008002002001002040

def placed (r c o : ℕ) : Bool := mask.testBit (key r c o)

/-- One orientation is the union of the full selected row and column of a 3 by 3 box. -/
def contributes (r c u v o : ℕ) : ℕ :=
  if u ≤ r ∧ v ≤ c ∧ (u = 2*(o/2) ∨ v = 2*(o%2)) then
    (placed (r-u) (c-v) o).toNat else 0

def covers (r c : ℕ) : ℕ :=
  ∑ u : Fin 3, ∑ v : Fin 3, ∑ o : Fin 4, contributes r c u v o

def demand (r c : ℕ) : ℕ := if r=0 ∧ (c=0 ∨ c=2) then 0 else 1

private theorem k_diag {r c : ℕ} (h : 5 ≤ r) (j : 5 ≤ c) (o : ℕ) :
    key (r+5) (c+5) o = key r c o := by
  simp only [key,phase]
  split_ifs <;> omega

private theorem k_right {r c : ℕ} (h : r+5 ≤ c) (o : ℕ) :
    key r (c+6) o = key r c o := by
  simp only [key,phase]
  split_ifs <;> omega

private theorem k_down {r c : ℕ} (h : c+5 ≤ r) (o : ℕ) :
    key (r+6) c o = key r c o := by
  simp only [key,phase]
  split_ifs <;> omega

private theorem diag (r c : ℕ) (hr : 7 ≤ r) (hc : 7 ≤ c) :
    covers (r+5) (c+5) = covers r c := by
  unfold covers
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro o _
  have hu := u.isLt; have hv := v.isLt
  have e : key (r+5-u.val) (c+5-v.val) o = key (r-u.val) (c-v.val) o := by
    rw [show r+5-u.val = r-u.val+5 by omega,show c+5-v.val = c-v.val+5 by omega]
    apply k_diag <;> omega
  simp [contributes,placed,e,show u.val ≤ r by omega,show v.val ≤ c by omega,
    show u.val ≤ r+5 by omega,show v.val ≤ c+5 by omega]

private theorem right (r c : ℕ) (h : r+7 ≤ c) : covers r (c+6) = covers r c := by
  unfold covers
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro o _
  have hu := u.isLt; have hv := v.isLt
  have e : key (r-u.val) (c+6-v.val) o = key (r-u.val) (c-v.val) o := by
    rw [show c+6-v.val=c-v.val+6 by omega]
    apply k_right; omega
  simp [contributes,placed,e,show v.val ≤ c by omega,show v.val ≤ c+6 by omega]

private theorem down (r c : ℕ) (h : c+7 ≤ r) : covers (r+6) c = covers r c := by
  unfold covers
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro o _
  have hu := u.isLt; have hv := v.isLt
  have e : key (r+6-u.val) (c-v.val) o = key (r-u.val) (c-v.val) o := by
    rw [show r+6-u.val=r-u.val+6 by omega]
    apply k_down; omega
  simp [contributes,placed,e,show u.val ≤ r by omega,show u.val ≤ r+6 by omega]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem finiteCheck : ∀ r c : Fin 24, covers r c = demand r c := by decide +kernel

/-- Exactly two cells in the infinite quadrant are uncovered. Every other cell has
one covering V, so distinct placed pentominoes are disjoint. -/
theorem exact_cover (r c : ℕ) : covers r c = demand r c := by
  by_cases b : r < 24 ∧ c < 24
  · exact finiteCheck ⟨r,b.1⟩ ⟨c,b.2⟩
  by_cases h : 12 ≤ r ∧ 12 ≤ c
  · have e := diag (r-5) (c-5) (by omega) (by omega)
    rw [show r-5+5=r by omega,show c-5+5=c by omega] at e
    rw [e,exact_cover (r-5) (c-5)]
    simp [demand,show r-5≠0 by omega,show r≠0 by omega]
  by_cases hrc : r < c
  · have e := right r (c-6) (by omega)
    rw [show c-6+6=c by omega] at e
    rw [e,exact_cover r (c-6)]
    simp [demand,show c-6≠0 by omega,show c-6≠2 by omega,show c≠0 by omega,show c≠2 by omega]
  · have e := down (r-6) c (by omega)
    rw [show r-6+6=r by omega] at e
    rw [e,exact_cover (r-6) c]
    simp [demand,show r-6≠0 by omega,show r≠0 by omega]
termination_by r+c
decreasing_by all_goals omega


/-- The same row-and-column definition as `OMA.S_oeis_a214294.vCells`. -/
def vCells (i j a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 3).image (fun k => (i + 2 * a, j + k)) ∪
    (Finset.range 3).image (fun k => (i + k, j + 2 * b))

theorem mem_vCells {r c i j : ℕ} (o : Fin 4) :
    (r,c) ∈ vCells i j (o.val/2) (o.val%2) ↔
      i ≤ r ∧ j ≤ c ∧ r-i < 3 ∧ c-j < 3 ∧
      (r-i = 2*(o.val/2) ∨ c-j = 2*(o.val%2)) := by
  have ho := o.isLt
  simp only [vCells, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨k,hk,hr,hc⟩ | ⟨k,hk,hr,hc⟩) <;> omega
  · rintro ⟨_,_,_,_,h|h⟩
    · left; exact ⟨c-j,by omega,by omega,by omega⟩
    · right; exact ⟨r-i,by omega,by omega,by omega⟩

abbrev Offset := Fin 3 × Fin 3 × Fin 4

/-- The set of covering placements, indexed by the cell's offsets from their anchors. -/
def covering (r c : ℕ) : Finset Offset :=
  Finset.univ.filter fun (u,v,o) =>
    u.val ≤ r ∧ v.val ≤ c ∧ placed (r-u.val) (c-v.val) o = true ∧
    (r,c) ∈ vCells (r-u.val) (c-v.val) (o.val/2) (o.val%2)

theorem covering_card (r c : ℕ) : (covering r c).card = demand r c := by
  rw [← exact_cover]
  unfold covers covering
  rw [Finset.card_filter]
  simp only [Finset.univ_product_univ.symm, Finset.sum_product]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro o _
  have hu := u.isLt; have hv := v.isLt
  simp only [mem_vCells, contributes]
  by_cases a : u.val ≤ r <;> by_cases b : v.val ≤ c <;> simp [a,b]
  have eu : r-(r-u.val)=u.val := by omega
  have ev : c-(c-v.val)=v.val := by omega
  simp [eu,ev,hu,hv]
  split_ifs <;> simp_all

end VPentominoQuadrant
#print axioms VPentominoQuadrant.covering_card
