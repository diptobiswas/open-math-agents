import CoprimeChainSearch
import CoprimeChainLoss
/-! Every representation in finitely many consecutive chains follows the
terminating search. The numerator and denominator need not be reduced. -/
namespace UnitaryResearch.CoprimeChainCover
open Nat UnitaryResearch.CoprimeChainSearch UnitaryResearch.CoprimeChainLoss
set_option maxHeartbeats 2200000
def raised (L : List ℕ) :=(L.map (fun x => 1+x)).prod
def Fits (s : State) (L : List ℕ) :=top s*L.prod=s.v*raised L
structure Ready (s : State) (L : List ℕ) : Prop where
  fit : Fits s L
  vp : 0<s.v
  xp : 0<s.x
  floor : ∀x∈L,2≤x
  sorted : L.Pairwise (·≤·)
  cop : L.Pairwise Nat.Coprime
  clean : ∀x∈L,x.Coprime s.used

theorem grow (x y : ℕ) (l : link x y) : 2*(x-1)≤y-1 :=by
  obtain ⟨h,hp,eq⟩:=l
  have c:=Nat.mul_le_mul_right x (Nat.le_self_pow hp.ne' 2)
  omega
private theorem pos (L : List ℕ) : 0<raised L :=by
  induction L with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (by omega : 0<1+x) ih
private theorem le_raised (L : List ℕ) : L.prod≤raised L :=by
  induction L with
  | nil => rfl
  | cons x xs ih => exact Nat.mul_le_mul (by omega : x≤1+x) ih
theorem allowedWith {R : ℕ→ℕ→Prop} (growth : ∀x y,R x y → 2*(x-1)≤y-1) {s : State} {y : ℕ} {L : List ℕ} (r : Ready s (y::L))
    (B : List (List ℕ)) (eq : B.flatten=y::L) (ch : ∀A∈B,A.IsChain R)
    (ct : B.length ≤ s.slots+1) : Allowed s y :=by
  let A:=y::L
  have yp:=r.floor y (by simp)
  have strict : A.prod<raised A :=by
    calc _=y*L.prod :=rfl
         _≤y*raised L :=Nat.mul_le_mul_left _ (le_raised L)
         _<(1+y)*raised L :=Nat.mul_lt_mul_of_pos_right (by omega) (pos L)
         _=_ :=rfl
  have small : s.v<top s :=by
    apply Nat.lt_of_mul_lt_mul_right (a:=A.prod)
    exact (Nat.mul_lt_mul_of_pos_left strict r.vp).trans_eq r.fit.symm
  have topq : (0:ℚ)<top s :=by exact_mod_cast r.vp.trans small
  have aq : (0:ℚ)<raised A :=by exact_mod_cast pos A
  have fQ : (top s:ℚ)*(A.prod:ℚ)=(s.v:ℚ)*(raised A:ℚ) :=by exact_mod_cast r.fit
  have f : (top s:ℚ)*remain A=(s.v:ℚ) :=by
    apply mul_right_cancel₀ aq.ne'
    rw [mul_assoc,show remain A*(raised A:ℚ)=(A.prod:ℚ) from exact_num A,fQ]
  have lo : (top s:ℚ)-s.v≤top s*loss A :=by
    have g:=mul_le_mul_of_nonneg_left (probability A).1 topq.le
    linarith only [g,f,show (top s:ℚ)*(1-loss A)=top s-top s*loss A by ring]
  have floor x (hx : x∈B.flatten) : y≤x :=by
    rw [eq] at hx
    rcases List.mem_cons.mp hx with rfl|mem
    · rfl
    · exact (List.pairwise_cons.mp r.sorted).1 _ mem
  have bound:=pieces growth yp B ch floor
  rw [eq] at bound
  have yq : (0:ℚ)<(y:ℚ)-1 :=sub_pos.mpr (by exact_mod_cast (show 1<y by omega))
  have lim : loss A≤(s.slots+1:ℕ)*(2/((y:ℚ)-1)) :=
    bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ct) (by positivity))
  have g:=(lo.trans (mul_le_mul_of_nonneg_left lim topq.le))
  have final : ((y:ℚ)-1)*((top s:ℚ)-s.v)≤2*(s.slots+1:ℕ)*top s :=by
    calc _≤((y:ℚ)-1)*((top s:ℚ)*((s.slots+1:ℕ)*(2/((y:ℚ)-1)))) :=mul_le_mul_of_nonneg_left g yq.le
         _=_ :=by field_simp
  refine ⟨small,yp,r.clean y (by simp),?_⟩
  unfold residue
  exact_mod_cast (show (((y-1:ℕ):ℚ))*((top s-s.v:ℕ):ℚ)≤((2*(s.slots+1)*top s:ℕ):ℚ) by
    push_cast [Nat.cast_sub (by omega : 1≤y),Nat.cast_sub small.le];push_cast at final;linarith)
theorem allowed {s : State} {y : ℕ} {L : List ℕ} (r : Ready s (y::L))
    (B : List (List ℕ)) (eq : B.flatten=y::L) (ch : ∀A∈B,A.IsChain link)
    (ct : B.length ≤ s.slots+1) : Allowed s y :=allowedWith grow r B eq ch ct
theorem advance {s t : State} {L : List ℕ} (r : Ready s (t.x::L)) (proper : Allowed s t.x)
    (used : t.used=s.used*t.x) (fit : Fits t L) (pos : 0<t.v) : Ready t L :=by
  have nx :=(List.pairwise_cons.mp r.cop).1
  refine ⟨fit,pos,by have :=proper.floor;omega,fun x hx => r.floor _ (List.mem_cons_of_mem _ hx),
    (List.pairwise_cons.mp r.sorted).2,(List.pairwise_cons.mp r.cop).2,?_⟩
  intro x hx
  rw [used]
  exact (r.clean x (List.mem_cons_of_mem _ hx)).mul_right ((nx x hx).symm)
theorem forward_tail {s : State} {y m : ℕ} {L : List ℕ} (r : Ready s (y::L)) (ok : Allowed s y)
    (mp : 0 < m) (hy : y+1=m*s.x) : Ready (forward s y) L :=by
  have quot : (y+1)/s.x=m :=hy ▸ Nat.mul_div_cancel m r.xp
  apply advance (t:=forward s y) r ok rfl
  · have fr:=r.fit
    change s.u*s.x*(y*L.prod)=s.v*((1+y)*raised L) at fr
    rw [Nat.add_comm 1,hy] at fr
    change s.u*y*L.prod=(y+1)/s.x*s.v*raised L
    rw [quot]
    exact Nat.eq_of_mul_eq_mul_left r.xp (by linear_combination (norm := ring_nf) fr)
  · change 0<(y+1)/s.x*s.v;rw [quot];exact Nat.mul_pos mp r.vp
theorem restart_tail {s : State} {y : ℕ} {L : List ℕ} (r : Ready s (y::L)) (ok : Allowed s y) :
    Ready (restart s y) L :=by
  apply advance (t:=restart s y) r ok rfl
  · have fr:=r.fit
    change top s*(y*L.prod)=s.v*((1+y)*raised L) at fr
    change top s*y*L.prod=(y+1)*s.v*raised L
    linear_combination (norm := ring_nf) fr
  · exact Nat.mul_pos (Nat.succ_pos y) r.vp
theorem tail {s t : State} {L : List ℕ} (st : Step s t) (r : Ready s (t.x::L)) : Ready t L :=by
  cases st with
  | follow ok _ lk => obtain ⟨h,_,hy⟩:=lk;exact forward_tail r ok (by positivity) hy
  | start ok _ => exact restart_tail r ok
theorem walk (s : State) (A : List ℕ) (B : List (List ℕ))
    (r : Ready s (A++B.flatten)) (a : (s.x::A).IsChain link) (c : ∀L∈B,L.IsChain link)
    (ct : B.length ≤ s.slots) :
    ∃t,Reach s t ∧ t.used=s.used*(A++B.flatten).prod :=by
  cases A with
  | cons y ys =>
    have one:=allowed r ((y::ys)::B) rfl (fun L h => by
      rcases List.mem_cons.mp h with rfl|mem;exact (List.isChain_cons_cons.mp a).2;exact c L mem)
      (by simpa using Nat.add_le_add_right ct 1)
    let t:=forward s y
    have st : Step s t :=Step.follow one r.xp (List.isChain_cons_cons.mp a).1
    obtain ⟨u,reach,prod⟩:=walk t ys B (tail st r) (List.isChain_cons_cons.mp a).2 c ct
    refine ⟨u,Reach.more st reach,?_⟩
    change u.used=s.used*(y*(ys++B.flatten).prod);rw [prod,(move st).2.1];exact Nat.mul_assoc ..
  | nil =>
    cases B with
    | nil => exact ⟨s,Reach.here _,by simp⟩
    | cons J Js =>
      have cc (L) (h : L∈Js) :=c L (List.mem_cons_of_mem _ h)
      have lp : 0<s.slots :=by simp only [List.length_cons] at ct;omega
      have ct' : Js.length ≤ s.slots-1 :=by simp only [List.length_cons] at ct;omega
      cases J with
      | nil =>
        exact walk s [] Js r a cc (by omega)
      | cons y ys =>
        have one:=allowed r ((y::ys)::Js) rfl c (ct.trans (by omega))
        let t:=restart s y
        have st : Step s t :=Step.start one lp
        obtain ⟨u,reach,prod⟩:=walk t ys Js (tail st r) (c (y::ys) (by simp)) cc ct'
        refine ⟨u,Reach.more st reach,?_⟩
        change u.used=s.used*(y*(ys++Js.flatten).prod);rw [prod,(move st).2.1];exact Nat.mul_assoc ..
termination_by A.length+B.flatten.length+B.length
decreasing_by all_goals subst_vars; simp <;> omega
def Represented (N D k z : ℕ) :=∃B : List (List ℕ),
  B.length≤k ∧ (∀L∈B,L.IsChain link) ∧ (∀x∈B.flatten,2≤x) ∧
  B.flatten.Pairwise (·≤·) ∧ B.flatten.Pairwise Nat.Coprime ∧
  N*B.flatten.prod=D*raised B.flatten ∧ z=B.flatten.prod
theorem finite {N D : ℕ} (dp : 0<D) (k : ℕ) : {z | Represented N D k z}.Finite :=by
  let s : State:=⟨N,D,1,k,1⟩
  apply ((CoprimeChainSearch.finite s).image State.used).subset
  rintro z ⟨B,ct,ch,fl,so,cp,eq,rfl⟩
  have r : Ready s ([]++B.flatten) :=⟨by simpa only [Fits,top,s,mul_one,List.nil_append] using eq,dp,Nat.zero_lt_one,fl,so,cp,by simp [s]⟩
  obtain ⟨u,re,vu⟩:=walk s [] B r (by simp) ch ct
  exact ⟨u,re,by simpa [s] using vu⟩
#print axioms finite
end UnitaryResearch.CoprimeChainCover
