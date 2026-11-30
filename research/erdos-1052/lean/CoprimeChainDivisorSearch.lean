import CoprimeChainReverseOrbit
import CoprimeChainLocalSearch
/-! Every sorted coprime divisibility search with a fixed number of
restarts terminates, without restrictions on multipliers or valuations. -/
namespace UnitaryResearch.CoprimeChainDivisorSearch
open Nat Finset
open UnitaryResearch.CoprimeChainSearch (State top residue Allowed forward restart)
set_option maxHeartbeats 1800000
def Next (s t : State) :=∃f : ℕ→ℕ,CoprimeChainLocalSearch.Next f s t
theorem move {s t : State} (st : Next s t) :
    Allowed s t.x ∧ t.used=s.used*t.x ∧ t.slots ≤ s.slots :=by
  obtain ⟨f,h⟩:=st;exact CoprimeChainLocalSearch.move f h
theorem vpos {s t : State} (st : Next s t) : 0<s.v :=by
  obtain ⟨f,h⟩:=st;exact (CoprimeChainLocalSearch.bounds f h).1
theorem fixed {s t : State} (st : Next s t) (eq : t.slots=s.slots) :
    ∃m : ℕ,2 ≤ m ∧ t.x+1=m*s.x ∧ t.u=s.u ∧ t.v=m*s.v :=by
  obtain ⟨f,h⟩:=st;exact CoprimeChainLocalSearch.fixed f h eq
theorem terminating : WellFounded (fun t s => Next s t) :=by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor;rintro ⟨run,path⟩
  have step (j : ℕ) : Next (run j) (run (j+1)) :=path j
  have ant : Antitone (fun j => (run j).slots) :=antitone_nat_of_succ_le (fun j => (move (step j)).2.2)
  have existsK : ∃k,∃j,(run j).slots=k :=⟨_,0,rfl⟩
  let k:=Nat.find existsK
  obtain ⟨j,start⟩ : ∃j,(run j).slots=k :=Nat.find_spec existsK
  let i:=j+1
  have stable (t : ℕ) : (run (i+t)).slots=k :=by
    apply le_antisymm
    · rw [←start];exact ant (by dsimp [i];omega)
    · exact Nat.find_min' existsK ⟨i+t,rfl⟩
  have data (t : ℕ) :=fixed (step (i+t)) (by rw [show i+t+1=i+(t+1) by omega,stable,stable])
  choose g posG chan sameU denom using data
  let X (t : ℕ):=(run (i+t)).x
  let R (t : ℕ):=residue (run (i+t))
  let U:=(run i).u
  have val (t : ℕ) : (run (i+t)).u=U :=by
    induction t with
    | zero => simp [U]
    | succ t ih => simpa only [←Nat.add_assoc] using (sameU t).trans ih
  have boundX (t : ℕ) : 2  ≤  X t :=by
    dsimp [X];rw [show i+t=(i+t-1)+1 by dsimp [i];omega];exact (move (step (i+t-1))).1.floor
  have used (a b : ℕ) (le : a  ≤  b) : (run a).used∣(run b).used :=by
    induction b,le using Nat.le_induction with
    | base => exact dvd_refl _
    | succ t _ ih => rw [(move (step t)).2.1];exact ih.trans (dvd_mul_right ..)
  have cp (a b : ℕ) (lt : a<b) : (X a).Coprime (X b) :=by
    let m:=i+a-1
    let l:=i+b-1
    have first : m+1=i+a :=by dsimp [m,i];omega
    have last : l+1=i+b :=by dsimp [l,i];omega
    have div : X a∣(run (m+1)).used :=by rw [(move (step m)).2.1,first];exact dvd_mul_left ..
    have big:=div.trans (used _ l (by dsimp [m,l,i];omega))
    have clean:=(move (step l)).1.clean
    rw [last] at clean
    exact clean.symm.coprime_dvd_left big
  have rn (t : ℕ) : (run (i+t)).v+R t=U*X t :=by
    have lo:=(move (step (i+t))).1.proper
    change _<(run (i+t)).u*(run (i+t)).x at lo
    dsimp [R,residue,top,X];rw [←val t];omega
  have rp (t : ℕ) : 0<R t :=Nat.sub_pos_of_lt (move (step (i+t))).1.proper
  have ch (t : ℕ) : X (t+1)+1=g t*X t :=by simpa only [X,←Nat.add_assoc] using chan t
  have rc (t : ℕ) : R (t+1)+U=g t*R t :=by
    have de : (run (i+(t+1))).v=g t*(run (i+t)).v :=by simpa only [←Nat.add_assoc] using denom t
    have n:=rn (t+1);rw [de] at n
    nlinarith only [n,congrArg (fun z : ℕ => g t*z) (rn t),congrArg (fun z : ℕ => U*z) (ch t)]
  have cap (t : ℕ) : R t  ≤  2*(k+1)*U :=by
    have cost:=(move (step (i+t))).1.room
    change ((run (i+t+1)).x-1)*R t  ≤  2*((run (i+t)).slots+1)*((run (i+t)).u*X t) at cost
    rw [stable,val] at cost
    have lt : X t  ≤  (run (i+t+1)).x-1 :=by
      have w:=Nat.mul_le_mul_right (X t) (posG t)
      have p:=boundX t;have rel:=chan t;change _=g t*X t at rel;omega
    have can : R t*X t  ≤  (2*(k+1)*U)*X t :=by
      calc _=X t*R t :=Nat.mul_comm ..
           _  ≤  _ :=(Nat.mul_le_mul_right (R t) lt).trans cost
           _=_ :=by ring
    exact Nat.le_of_mul_le_mul_right can (by have :=boundX t;omega)
  let V (t : ℕ):=(run (i+t)).v
  have vp t : 0<V t :=vpos (step (i+t))
  have vs t : V (t+1)=g t*V t :=by simpa only [V,←Nat.add_assoc] using denom t
  have up : 0<U :=by
    have eq:=rn 0;have pr:=rp 0;by_contra! zero;rw [show U=0 by omega,zero_mul] at eq;omega
  exact CoprimeChainReverseOrbit.impossible up posG boundX cp ch rp cap rc vp vs rn
theorem finite_next (s : State) : {t | Next s t}.Finite :=by
  let B:=2*(s.slots+1)*top s+2
  let I:=Finset.range B
  apply ((I.image (forward s)∪I.image (restart s)).finite_toSet).subset
  rintro t ⟨f,st⟩
  have a:=(CoprimeChainLocalSearch.move f st).1
  have rp : 1 ≤ residue s :=Nat.sub_pos_of_lt a.proper
  have lower:=(Nat.mul_le_mul_left (t.x-1) rp).trans a.room
  have mem : t.x∈I :=mem_range.mpr (by dsimp [B];rw [mul_one] at lower;omega)
  cases st with
  | follow _ _ _ _ _ _ => exact mem_union_left _ (mem_image.mpr ⟨_,mem,rfl⟩)
  | start _ _ _ _ => exact mem_union_right _ (mem_image.mpr ⟨_,mem,rfl⟩)
inductive Reach : State→State→Prop
  | here (s) : Reach s s
  | more {s t u} : Next s t → Reach t u → Reach s u
theorem widen {f : ℕ→ℕ} {s t : State} (h : CoprimeChainLocalSearch.Reach f s t) : Reach s t :=by
  induction h with
  | here s => exact Reach.here s
  | more st _ ih => exact Reach.more ⟨f,st⟩ ih
theorem finite (s : State) : {t | Reach s t}.Finite :=by
  induction s using terminating.induction with
  | h s ih =>
    apply ((Set.finite_singleton s).union ((finite_next s).biUnion (fun t ht => ih t ht))).subset
    intro t rt;cases rt with
    | here => exact Or.inl rfl
    | more st rest => exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,st,rest⟩)
#print axioms terminating
#print axioms finite
end UnitaryResearch.CoprimeChainDivisorSearch
