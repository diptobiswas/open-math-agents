import SharedForest
import SharedParts

/-! Soundness of the finite upper-bound tree for odd prime-power components. -/
namespace UnitaryResearch.SharedRules
open Finset UnitaryResearch.SplitModel UnitaryResearch.SharedProjection UnitaryResearch.ComponentModel UnitaryResearch.SparseKernel
open UnitaryResearch.SparseState (abund partialRatio)
open UnitaryResearch.SparseTransitions (products nexts newFree)
set_option maxHeartbeats 2000000
def High (n : ℕ) := Erdos1052.IsUnitaryPerfect n ∧ Thin n ∧ 36≤n.factorization 2
structure State (n : ℕ) (A F : List ℕ) (t : ℕ) : Prop where
  subset : A.toFinset⊆nodes n
  available : F.toFinset⊆A.toFinset
  unused : ∀ q∈nodes n\A.toFinset,∀ c∈A.toFinset,c∣q+1 → c∈F.toFinset
  lower : ∀ q∈nodes n\A.toFinset,t≤q

theorem start (n : ℕ) : State n [] [] 3 := by
  refine ⟨by simp,by simp,by simp,fun q hq => (component (SplitModel.subset (mem_sdiff.mp hq).1)).2.2⟩

def cap (A F : List ℕ) (H : ℕ) : ℚ :=
  (1+1/(2:ℚ)^36)*partialRatio A*weight H^F.toFinset.card*(((H:ℚ)+1)/(H-3))*(1/(1-2*eps/(1-eps)))

private theorem split {n : ℕ} (h : High n) {A F : List ℕ} {t : ℕ} (st : State n A F t) :
    2*(1-eps) ≤ (1+1/(2:ℚ)^n.factorization 2)*partialRatio A*abund (nodes n\A.toFinset) ∧
    (1+1/(2:ℚ)^n.factorization 2)*partialRatio A*abund (nodes n\A.toFinset) ≤ 2 := by
  have eq := SharedProjection.bounds h.1 h.2.1
  have part : abund (nodes n\A.toFinset)*partialRatio A=abund (nodes n) := prod_sdiff st.subset
  rw [←part] at eq
  constructor <;> linarith only [eq.1,eq.2]

theorem heavy {n : ℕ} (h : High n) {A F : List ℕ} {t : ℕ} (st : State n A F t) (high : 2≤partialRatio A) : False := by
  have tail : 1≤abund (nodes n\A.toFinset) := one_le_prod (fun p _ => by linarith [show (0:ℚ)≤1/p by positivity])
  have pos : 1<(1+1/(2:ℚ)^n.factorization 2) := by linarith [show (0:ℚ)<1/2^n.factorization 2 by positivity]
  have large := mul_lt_mul_of_pos_right pos (show 0<partialRatio A by linarith)
  have eq := (split h st).2
  have bigger := le_mul_of_one_le_right (show 0≤(1+1/(2:ℚ)^n.factorization 2)*partialRatio A by positivity) tail
  linarith

private theorem next {n : ℕ} (h : High n) {A F : List ℕ} {t : ℕ} (st : State n A F t)
    {H : ℕ} (big : 4≤H) (gap : cap A F H<2*(1-eps)) :
    ∃ q∈nodes n\A.toFinset,q<H ∧ ∀ u∈nodes n\A.toFinset,q≤u := by
  classical
  let R := nodes n\A.toFinset
  have found : ∃ q∈R,q<H := by
    by_contra! none
    have b := SharedForest.tail h.1 h.2.1 st.subset st.available st.unused big none
    have bin := add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^36)
      (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) h.2.2)) 1
    have a0 : 0≤partialRatio A := by unfold partialRatio abund; positivity
    have r0 : 0≤abund R := prod_nonneg (fun _ _ => by positivity)
    have up := mul_le_mul (mul_le_mul_of_nonneg_right bin a0) b r0 (by positivity)
    have low := (split h st).1
    dsimp only [cap] at gap
    linarith only [low,up,gap]
  obtain ⟨q,hq,lt⟩ := found
  have ne : R.Nonempty := ⟨q,hq⟩
  exact ⟨R.min' ne,min'_mem _ _,(min'_le _ _ hq).trans_lt lt,fun u hu => min'_le _ _ hu⟩

theorem descend {n : ℕ} (h : High n) {A F : List ℕ} {t q : ℕ} (st : State n A F t)
    (mem : q∈nodes n \ A.toFinset) (least : ∀ u ∈ nodes n \ A.toFinset, q≤u) :
    State n (q::A) (newFree q F) (q+1) := by
  classical
  have qs := (mem_sdiff.mp mem).1
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.toFinset_cons,Finset.insert_subset_iff] using And.intro qs st.subset
  · intro c hc
    simp only [newFree,List.toFinset_cons,mem_insert,List.mem_toFinset,List.mem_filter,
      decide_eq_true_eq] at hc ⊢
    rcases hc with rfl|⟨cf,_⟩
    · exact Or.inl rfl
    · exact Or.inr (List.mem_toFinset.mp (st.available (List.mem_toFinset.mpr cf)))
  · intro u hu c hc d
    obtain ⟨us,out⟩ := mem_sdiff.mp hu
    simp only [List.toFinset_cons,mem_insert,not_or] at out
    have old := mem_sdiff.mpr ⟨us,out.2⟩
    simp only [List.toFinset_cons,mem_insert] at hc
    rcases hc with rfl|ca
    · simp [newFree]
    · have cf := st.unused u old c ca d
      have good : ¬c∣q+1 := fun bad => out.1 (unique_parent (st.subset ca) (SplitModel.subset us) (SplitModel.subset qs) d bad)
      simp only [newFree,List.toFinset_cons,mem_insert,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact Or.inr ⟨List.mem_toFinset.mp cf,good⟩
  · intro u hu
    obtain ⟨us,out⟩ := mem_sdiff.mp hu
    simp only [List.toFinset_cons,mem_insert,not_or] at out
    have le := least u (mem_sdiff.mpr ⟨us,out.2⟩)
    omega


private theorem product_mem (F : List ℕ) (C : Finset ℕ) (sub : C⊆F.toFinset) :
    (∏ r ∈ C,r) ∈ products F := by
  induction F generalizing C with
  | nil =>
    have emp : C=∅ := by simpa using sub
    simp [emp,products]
  | cons c F ih =>
    rw [List.toFinset_cons] at sub
    if hc : c∈C then
      have smaller : C.erase c ⊆ F.toFinset := by
        intro p hp
        have x := sub (mem_of_mem_erase hp)
        exact (mem_insert.mp x).resolve_left (ne_of_mem_erase hp)
      have mem := ih (C.erase c) smaller
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,mem,Finset.mul_prod_erase C (fun r : ℕ => r) hc⟩
    else
      have smaller : C ⊆ F.toFinset := by
        intro p hp
        exact (mem_insert.mp (sub hp)).resolve_left (fun e => hc (e ▸ hp))
      exact List.mem_append_left _ (ih C smaller)

private theorem enumerated {n : ℕ} (h : High n) {A F : List ℕ} {t q H M : ℕ} (st : State n A F t)
    (mem : q∈nodes n\A.toFinset) (least : ∀ u∈nodes n\A.toFinset,q≤u) (lh : q<H) (lim : H<2^M) (cut : H<2*K) :
    q∈nexts F t H M := by
  obtain ⟨C,cs,v,vp,eq,data⟩ := SharedParts.parts h.1 (SplitModel.subset (mem_sdiff.mp mem).1) (nohit h.2.1 (SplitModel.subset (mem_sdiff.mp mem).1) lh cut)
  have chosen : C⊆F.toFinset := by
    intro c hc
    have c3 := (component (SplitModel.subset (cs hc))).2.2
    have val := (data c hc).2
    have a : c∈A.toFinset := by
      by_contra out
      have le := least c (mem_sdiff.mpr ⟨cs hc,out⟩)
      omega
    exact st.unused q mem c a (data c hc).1
  have dpos : 0<∏ c∈C,c := prod_pos (fun c hc => by have := (component (SplitModel.subset (cs hc))).2.2; omega)
  have vl : v<M := by
    by_contra! ge
    have le := Nat.pow_le_pow_right (by decide : 0<2) ge
    have a := Nat.le_mul_of_pos_right (2^v) dpos
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_,product_mem F C chosen,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr vl,?_⟩,?_⟩⟩
  · apply decide_eq_true
    have lower := st.lower q mem
    omega
  · omega

def reject (q : ℕ) (A ds : List ℕ) :=
  A.any (fun a => decide (¬q.Coprime a)) ||
    ds.any (fun d => decide (1<d ∧ d<q ∧ d∣q ∧ d.Coprime (q/d)))

private theorem keep {n q : ℕ} {A F : List ℕ} {t : ℕ} (st : State n A F t)
    (mem : q∈nodes n\A.toFinset) {ds : List ℕ} : ¬reject q A ds=true := by
  intro bad
  rcases Bool.or_eq_true_iff.mp bad with share|split
  · obtain ⟨a,ha,no⟩ := List.any_eq_true.mp share
    exact of_decide_eq_true no (coprime (SplitModel.subset (mem_sdiff.mp mem).1) (SplitModel.subset (st.subset (List.mem_toFinset.mpr ha)))
      (fun eq => (mem_sdiff.mp mem).2 (eq ▸ List.mem_toFinset.mpr ha)))
  · obtain ⟨d,_,bit⟩ := List.any_eq_true.mp split
    obtain ⟨lo,hi,dv,cp⟩ := of_decide_eq_true bit
    obtain ⟨p,e,pp,ep,eq⟩ := (component (SplitModel.subset (mem_sdiff.mp mem).1)).2.1
    have pr := Nat.prime_iff.mpr pp
    have dq : q/d∣q := Nat.div_dvd_of_dvd dv
    rw [←eq] at dv dq
    obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow pr).mp dv
    obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow pr).mp dq
    rw [eq] at ej
    have d1 : 1<q/d := by
      have ed := Nat.mul_div_cancel' (show d∣q by rwa [←eq])
      by_contra! le
      have l := Nat.mul_le_mul_left d le
      omega
    have ip : i≠0 := by intro z; simp [z] at ei; omega
    have jp : j≠0 := by intro z; simp [z] at ej; omega
    have c1 : p∣d := ei ▸ dvd_pow_self p ip
    have c2 : p∣q/d := ej ▸ dvd_pow_self p jp
    exact pr.not_dvd_one (cp ▸ Nat.dvd_gcd c1 c2)

theorem step {n : ℕ} (h : High n) {A F : List ℕ} {t : ℕ} (st : State n A F t)
    (H M : ℕ) (ds kids : List ℕ) (big : 4≤H) (lim : H<2^M ∧ H<2*K) (gap : cap A F H<2*(1-eps))
    (valid : (nexts F t H M).all (fun p => kids.contains p || reject p A ds)=true)
    (cont : ∀ p∈kids, State n (p::A) (newFree p F) (p+1) → False) : False := by
  obtain ⟨q,mem,lt,least⟩ := next h st big gap
  have ok := List.all_eq_true.mp valid q (enumerated h st mem least lt lim.1 lim.2)
  rcases Bool.or_eq_true_iff.mp ok with yes|no
  · exact cont q (List.contains_iff_mem.mp yes) (descend h st mem least)
  · exact keep st mem no

#print axioms heavy
#print axioms step
end UnitaryResearch.SharedRules
