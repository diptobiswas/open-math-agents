import CoprimeChainCover
/-! Deleting k entries to obtain a chain allows at most 2k+1
consecutive chain pieces in the original ordered list. -/
namespace UnitaryResearch.CoprimeChainInsertions
open UnitaryResearch.CoprimeChainSearch
set_option maxHeartbeats 1200000
noncomputable def edge (x y : ℕ) : ℕ :=by classical exact if link x y then 0 else 1
noncomputable def cuts : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x::y::ys => edge x y+cuts (y::ys)
theorem edge_le (x y : ℕ) : edge x y≤1 :=by classical unfold edge;split <;> omega
theorem insert_bound (A B : List ℕ) (v : ℕ) :
    cuts (A++v::B)≤cuts (A++B)+2 :=by
  induction A with
  | nil =>
    cases B with
    | nil => exact (by decide : 0≤0+2)
    | cons y ys => simpa only [List.nil_append,cuts] using (by have :=edge_le v y;omega : edge v y+cuts (y::ys)≤cuts (y::ys)+2)
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases B with
      | nil => simp only [List.cons_append,List.nil_append,cuts,add_zero];have :=edge_le x v;omega
      | cons y ys =>
        simp only [List.cons_append,List.nil_append,cuts]
        have :=edge_le x v;have :=edge_le v y;omega
    | cons y ys =>
      simp only [List.cons_append,cuts] at ih ⊢;omega
theorem sublist {A B : List ℕ} (sub : A.Sublist B) (C : List ℕ) :
    cuts (C++B)≤cuts (C++A)+2*(B.length-A.length) :=by
  induction sub generalizing C with
  | slnil => simp
  | @cons A B a h ih =>
    have b:=insert_bound C B a
    have z:=ih C
    have len:=h.length_le
    simp only [List.length_cons];omega
  | @cons_cons A B a h ih =>
    have b:=ih (C++[a])
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_cons,Nat.add_sub_add_right] using b
theorem zero {A : List ℕ} (h : A.IsChain link) : cuts A=0 :=by
  classical
  match A with
  | [] => rfl
  | [_] => rfl
  | x::y::ys =>
    have z:=List.isChain_cons_cons.mp h
    simp [cuts,edge,z.1,zero z.2]
theorem split (x : ℕ) (xs : List ℕ) : ∃A : List ℕ,∃B : List (List ℕ),
    (x::A)++B.flatten=x::xs ∧ (x::A).IsChain link ∧ (∀L∈B,L.IsChain link) ∧ B.length=cuts (x::xs) :=by
  classical
  induction xs generalizing x with
  | nil => exact ⟨[],[],rfl,by simp,by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨A,B,eq,ch,rest,ct⟩:=ih y
    by_cases l : link x y
    · exact ⟨y::A,B,congrArg (x::·) eq,List.isChain_cons_cons.mpr ⟨l,ch⟩,rest,by simpa [cuts,edge,l] using ct⟩
    · refine ⟨[],(y::A)::B,congrArg (x::·) eq,by simp,?_,?_⟩
      · intro L hl;rcases List.mem_cons.mp hl with rfl|mem;exact ch;exact rest L mem
      · simp [cuts,edge,l,ct,Nat.add_comm]
theorem cover {A B : List ℕ} (ch : A.IsChain link) (sub : A.Sublist B) (k : ℕ)
    (ct : B.length≤A.length+k) : ∃V : List (List ℕ),
    V.length≤2*k+1 ∧ V.flatten=B ∧ ∀L∈V,L.IsChain link :=by
  have bound:=sublist sub []
  simp only [List.nil_append,zero ch,zero_add] at bound
  cases B with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | cons x xs =>
    obtain ⟨P,Q,eq,first,other,nparts⟩:=split x xs
    refine ⟨(x::P)::Q,by simp only [List.length_cons];omega,eq,?_⟩
    intro L h;rcases List.mem_cons.mp h with rfl|mem;exact first;exact other _ mem
#print axioms cover
end UnitaryResearch.CoprimeChainInsertions
