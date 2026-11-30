import CofactorDivisorChains
/-! A search for a slightly smaller target can be simulated by the
finite search for a fixed upper target with additional unused starts. -/
namespace UnitaryResearch.CoprimeChainGapTransport
open Nat
open UnitaryResearch.CoprimeChainSearch (State top residue Allowed forward restart)
open UnitaryResearch.CoprimeChainDivisorSearch (Next Reach)
set_option maxHeartbeats 2200000
structure Match (N D A P extra : ℕ) (s a : State) : Prop where
  ueq : N*a.u=A*s.u
  veq : D*a.v=P*s.v
  xeq : s.x=a.x
  used : s.used=a.used
  slots : s.slots=a.slots+extra
theorem room {N D A P extra M : ℕ} {s a : State} {y : ℕ} (h : Match N D A P extra s a)
    (np : 0<N) (dp : 0<D) (pp : 0<P) (below : D*A ≤ N*P)
    (close : 2*(N*P-D*A)*M ≤ N*P) (ts : top s ≤ M) (sl : a.slots+1 ≤ extra)
    (ok : Allowed a y) : Allowed s y :=by
  let L:=N*P
  let H:=D*A
  let C:=N*D
  have lp : 0<L :=Nat.mul_pos np pp
  have cp : 0<C :=Nat.mul_pos np dp
  have eqT : C*top a=H*top s :=by
    change (N*D)*(a.u*a.x)=(D*A)*(s.u*s.x)
    rw [h.xeq];linear_combination (norm := ring_nf) (D*a.x)*h.ueq
  have eqV : C*a.v=L*s.v :=by
    change N*D*a.v=N*P*s.v
    rw [Nat.mul_assoc,Nat.mul_assoc,h.veq]
  have proper : s.v<top s :=by
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    calc L*s.v=C*a.v :=eqV.symm
         _<C*top a :=Nat.mul_lt_mul_of_pos_left ok.proper cp
         _=H*top s :=eqT
         _ ≤ L*top s :=Nat.mul_le_mul_right _ below
  refine ⟨proper,ok.floor,h.used ▸ ok.clean,?_⟩
  have gap : L*residue s=C*residue a+(L-H)*top s :=by
    have es:=Nat.sub_add_cancel proper.le
    have ea:=Nat.sub_add_cancel ok.proper.le
    have el:=Nat.sub_add_cancel below
    change residue s+s.v=top s at es
    change residue a+a.v=top a at ea
    change L-H+H=L at el
    nlinarith only [congrArg (fun n : ℕ => L*n) es,congrArg (fun n : ℕ => C*n) ea,
      congrArg (fun n : ℕ => n*top s) el,eqV,eqT]
  have ecap : 2*((L-H)*top s) ≤ L :=by
    calc _=(2*(L-H))*top s :=by ring
         _ ≤ _ :=(Nat.mul_le_mul_left _ ts).trans close
  have pos : 1 ≤ residue s :=Nat.sub_pos_of_lt proper
  have full : L ≤ L*residue s :=by simpa only [mul_one] using Nat.mul_le_mul_left L pos
  have half : L*residue s ≤ 2*C*residue a :=by nlinarith only [gap,ecap,full]
  apply Nat.le_of_mul_le_mul_left _ lp
  calc L*((y-1)*residue s)=(y-1)*(L*residue s) :=by ring
       _ ≤ (y-1)*(2*C*residue a) :=Nat.mul_le_mul_left _ half
       _=2*C*((y-1)*residue a) :=by ring
       _ ≤ 2*C*(2*(a.slots+1)*top a) :=Nat.mul_le_mul_left _ ok.room
       _=(4*(a.slots+1))*(H*top s) :=by rw [←eqT];ring
       _ ≤ (2*(s.slots+1))*(L*top s) :=Nat.mul_le_mul
         (by have :=h.slots;omega) (Nat.mul_le_mul_right _ below)
       _=L*(2*(s.slots+1)*top s) :=by ring
theorem advance {N D A P extra M : ℕ} {s a b : State} (h : Match N D A P extra s a)
    (np : 0<N) (dp : 0<D) (pp : 0<P) (below : D*A ≤ N*P)
    (close : 2*(N*P-D*A)*M ≤ N*P) (ts : top s ≤ M) (sl : a.slots+1 ≤ extra)
    (st : Next a b) : ∃t,Next s t ∧ Match N D A P extra t b :=by
  obtain ⟨f,step⟩:=st
  have vpos (vp : 0<a.v) : 0<s.v :=by
    by_contra! no;have eq:=h.veq;rw [show s.v=0 by omega,mul_zero] at eq
    have :=Nat.mul_pos dp vp;omega
  cases step with
  | @follow y m ok xp vp mp eq _ =>
    have next:=room h np dp pp below close ts sl ok
    have xeq : y+1=m*s.x :=by rwa [h.xeq]
    refine ⟨forward s y,⟨(forward s y).v.factorization, CoprimeChainLocalSearch.Next.follow next
      (h.xeq ▸ xp) (vpos vp) mp xeq (fun _ _ _ => le_rfl)⟩,?_⟩
    refine ⟨h.ueq,?_,rfl,by change s.used*y=a.used*y;rw [h.used],h.slots⟩
    change D*(((y+1)/a.x)*a.v)=P*(((y+1)/s.x)*s.v)
    rw [h.xeq]
    linear_combination (norm := ring_nf) ((y+1)/a.x)*h.veq
  | @start y ok vp pos _ =>
    have next:=room h np dp pp below close ts sl ok
    refine ⟨restart s y,⟨(restart s y).v.factorization,CoprimeChainLocalSearch.Next.start next
      (vpos vp) (by have :=h.slots;omega) (fun _ _ _ => le_rfl)⟩,?_⟩
    refine ⟨?_,?_,rfl,by change s.used*y=a.used*y;rw [h.used],?_⟩
    · change N*(a.u*a.x)=A*(s.u*s.x);rw [h.xeq];linear_combination (norm := ring_nf) a.x*h.ueq
    · change D*((y+1)*a.v)=P*((y+1)*s.v);linear_combination (norm := ring_nf) (y+1)*h.veq
    · change s.slots-1=a.slots-1+extra;have :=h.slots;omega
theorem concat {s t u : State} (p : Reach s t) (q : Reach t u) : Reach s u :=by
  induction p with
  | here => exact q
  | more st _ ih => exact Reach.more st (ih q)
theorem transport {N D A P extra M : ℕ} {root s a b : State}
    (np : 0<N) (dp : 0<D) (pp : 0<P) (below : D*A ≤ N*P)
    (close : 2*(N*P-D*A)*M ≤ N*P) (ts : ∀t,Reach root t → top t ≤ M)
    (path : Reach a b) (h : Match N D A P extra s a) (reach : Reach root s) (sl : a.slots+1 ≤ extra) :
    ∃t,Reach root t ∧ t.used=b.used :=by
  induction path generalizing s with
  | here =>
    exact ⟨s,reach,h.used⟩
  | more st tail ih =>
    obtain ⟨t,ns,tb⟩:=advance h np dp pp below close (ts s reach) sl st
    exact ih tb (concat reach (Reach.more ns (Reach.here _))) (by have :=(CoprimeChainDivisorSearch.move st).2.2;omega)
#print axioms transport
end UnitaryResearch.CoprimeChainGapTransport
