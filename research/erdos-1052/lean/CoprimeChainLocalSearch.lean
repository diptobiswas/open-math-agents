import CoprimeChainLocalOrbit
import CoprimeChainSearch
/-! Terminating divisor-chain search under a bound on every fixed odd
prime valuation in the running denominator. The bound may depend on the prime. -/
namespace UnitaryResearch.CoprimeChainLocalSearch
open Nat Finset
open UnitaryResearch.CoprimeChainSearch (State top residue Allowed forward restart)
open UnitaryResearch.CoprimeChainLocalOrbit (Limits)
set_option maxHeartbeats 1800000
variable (f : ℕ→ℕ)
inductive Next (f : ℕ→ℕ) : State→State→Prop
  | follow {s y m} : Allowed s y → 0<s.x → 0<s.v → 2 ≤ m → y+1=m*s.x →
      Limits f (forward s y).v → Next f s (forward s y)
  | start {s y} : Allowed s y → 0<s.v → 0<s.slots → Limits f (restart s y).v → Next f s (restart s y)
theorem move {s t : State} (st : Next f s t) :
    Allowed s t.x ∧ t.used=s.used*t.x ∧ t.slots ≤ s.slots :=by
  cases st <;> exact ⟨by assumption,rfl,by simp [forward,restart]⟩
theorem bounds {s t : State} (st : Next f s t) : 0<s.v ∧ Limits f t.v :=by cases st <;> exact ⟨by assumption,by assumption⟩
theorem fixed {s t : State} (st : Next f s t) (eq : t.slots=s.slots) :
    ∃m : ℕ,2 ≤ m ∧ t.x+1=m*s.x ∧ t.u=s.u ∧ t.v=m*s.v :=by
  cases st with
  | follow a xp _ mp hy _ =>
    refine ⟨_,mp,hy,rfl,?_⟩
    change (_+1)/s.x*s.v=_;rw [hy,Nat.mul_div_cancel _ xp]
  | start _ _ pos _ => change _-1=_ at eq;omega
theorem terminating : WellFounded (fun t s => Next f s t) :=by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor;rintro ⟨run,path⟩
  have step (j : ℕ) : Next f (run j) (run (j+1)) :=path j
  have ant : Antitone (fun j => (run j).slots) :=antitone_nat_of_succ_le (fun j => (move f (step j)).2.2)
  have existsK : ∃k,∃j,(run j).slots=k :=⟨_,0,rfl⟩
  let k:=Nat.find existsK
  obtain ⟨j,start⟩ : ∃j,(run j).slots=k :=Nat.find_spec existsK
  let i:=j+1
  have stable (t : ℕ) : (run (i+t)).slots=k :=by
    apply le_antisymm
    · rw [←start];exact ant (by dsimp [i];omega)
    · exact Nat.find_min' existsK ⟨i+t,rfl⟩
  have data (t : ℕ) :=fixed f (step (i+t)) (by rw [show i+t+1=i+(t+1) by omega,stable,stable])
  choose g posG chan sameU denom using data
  let X (t : ℕ):=(run (i+t)).x
  let R (t : ℕ):=residue (run (i+t))
  let U:=(run i).u
  have val (t : ℕ) : (run (i+t)).u=U :=by
    induction t with
    | zero => simp [U]
    | succ t ih => simpa only [←Nat.add_assoc] using (sameU t).trans ih
  have boundX (t : ℕ) : 2 ≤ X t :=by
    dsimp [X];rw [show i+t=(i+t-1)+1 by dsimp [i];omega];exact (move f (step (i+t-1))).1.floor
  have used (a b : ℕ) (le : a ≤ b) : (run a).used∣(run b).used :=by
    induction b,le using Nat.le_induction with
    | base => exact dvd_refl _
    | succ t _ ih => rw [(move f (step t)).2.1];exact ih.trans (dvd_mul_right ..)
  have cp (a b : ℕ) (lt : a<b) : (X a).Coprime (X b) :=by
    let m:=i+a-1
    let l:=i+b-1
    have first : m+1=i+a :=by dsimp [m,i];omega
    have last : l+1=i+b :=by dsimp [l,i];omega
    have div : X a∣(run (m+1)).used :=by rw [(move f (step m)).2.1,first];exact dvd_mul_left ..
    have big:=div.trans (used _ l (by dsimp [m,l,i];omega))
    have clean:=(move f (step l)).1.clean
    rw [last] at clean
    exact clean.symm.coprime_dvd_left big
  have rn (t : ℕ) : (run (i+t)).v+R t=U*X t :=by
    have lo:=(move f (step (i+t))).1.proper
    change _<(run (i+t)).u*(run (i+t)).x at lo
    dsimp [R,residue,top,X];rw [←val t];omega
  have rp (t : ℕ) : 0<R t :=Nat.sub_pos_of_lt (move f (step (i+t))).1.proper
  have ch (t : ℕ) : X (t+1)+1=g t*X t :=by simpa only [X,←Nat.add_assoc] using chan t
  have rc (t : ℕ) : R (t+1)+U=g t*R t :=by
    have de : (run (i+(t+1))).v=g t*(run (i+t)).v :=by simpa only [←Nat.add_assoc] using denom t
    have n:=rn (t+1);rw [de] at n
    nlinarith only [n,congrArg (fun z : ℕ => g t*z) (rn t),congrArg (fun z : ℕ => U*z) (ch t)]
  have cap (t : ℕ) : R t ≤ 2*(k+1)*U :=by
    have cost:=(move f (step (i+t))).1.room
    change ((run (i+t+1)).x-1)*R t ≤ 2*((run (i+t)).slots+1)*((run (i+t)).u*X t) at cost
    rw [stable,val] at cost
    have lt : X t ≤ (run (i+t+1)).x-1 :=by
      have w:=Nat.mul_le_mul_right (X t) (posG t)
      have p:=boundX t;have rel:=chan t;change _=g t*X t at rel;omega
    have can : R t*X t ≤ (2*(k+1)*U)*X t :=by
      calc _=X t*R t :=Nat.mul_comm ..
           _ ≤ _ :=(Nat.mul_le_mul_right (R t) lt).trans cost
           _=_ :=by ring
    exact Nat.le_of_mul_le_mul_right can (by have :=boundX t;omega)
  let V (t : ℕ):=(run (i+t)).v
  have vp t : 0<V t :=(bounds f (step (i+t))).1
  have vs t : V (t+1)=g t*V t :=by simpa only [V,←Nat.add_assoc] using denom t
  have control t : Limits f (V t) :=by
    have h:=(bounds f (step (i+t-1))).2
    rwa [show i+t-1+1=i+t by dsimp [i];omega] at h
  exact CoprimeChainLocalOrbit.impossible posG boundX cp ch rp cap rc vp vs control
theorem finite_next (s : State) : {t | Next f s t}.Finite :=by
  let B:=2*(s.slots+1)*top s+2
  let I:=Finset.range B
  apply ((I.image (forward s)∪I.image (restart s)).finite_toSet).subset
  intro t st
  have a:=(move f st).1
  have rp : 1 ≤ residue s :=Nat.sub_pos_of_lt a.proper
  have lower:=(Nat.mul_le_mul_left (t.x-1) rp).trans a.room
  have mem : t.x∈I :=mem_range.mpr (by dsimp [B];rw [mul_one] at lower;omega)
  cases st with
  | follow _ _ _ _ _ _ => exact mem_union_left _ (mem_image.mpr ⟨_,mem,rfl⟩)
  | start _ _ _ _ => exact mem_union_right _ (mem_image.mpr ⟨_,mem,rfl⟩)
inductive Reach (f : ℕ→ℕ) : State→State→Prop
  | here (s) : Reach f s s
  | more {s t u} : Next f s t → Reach f t u → Reach f s u
theorem finite (s : State) : {t | Reach f s t}.Finite :=by
  induction s using (terminating f).induction with
  | h s ih =>
    apply ((Set.finite_singleton s).union ((finite_next f s).biUnion (fun t ht => ih t ht))).subset
    intro t rt;cases rt with
    | here => exact Or.inl rfl
    | more st rest => exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,st,rest⟩)
#print axioms terminating
#print axioms finite
end UnitaryResearch.CoprimeChainLocalSearch
