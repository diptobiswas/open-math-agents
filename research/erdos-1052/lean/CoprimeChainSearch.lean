import CoprimeChainOrbit
/-! A finitely branching search for factorizations of a rational number as
a product of unitary abundancies, with boundedly many restarts of a chain. -/
namespace UnitaryResearch.CoprimeChainSearch
open Nat Finset
set_option maxHeartbeats 2000000
structure State where
  u : ℕ
  v : ℕ
  x : ℕ
  slots : ℕ
  used : ℕ
  deriving DecidableEq
def top (s : State) :=s.u*s.x
def residue (s : State) :=top s-s.v
def forward (s : State) (y : ℕ) : State :=⟨s.u,(y+1)/s.x*s.v,y,s.slots,s.used*y⟩
def restart (s : State) (y : ℕ) : State :=⟨top s,(y+1)*s.v,y,s.slots-1,s.used*y⟩
def link (x y : ℕ) :=∃h : ℕ,0<h ∧ y+1=2^h*x
structure Allowed (s : State) (y : ℕ) : Prop where
  proper : s.v<top s
  floor : 2≤y
  clean : y.Coprime s.used
  room : (y-1)*residue s≤2*(s.slots+1)*top s
inductive Step : State → State → Prop
  | follow {s y} : Allowed s y → 0<s.x → link s.x y → Step s (forward s y)
  | start {s y} : Allowed s y → 0<s.slots → Step s (restart s y)
theorem move {s t : State} (st : Step s t) :
    Allowed s t.x ∧ t.used=s.used*t.x ∧ t.slots ≤ s.slots :=by cases st <;> exact ⟨by assumption,rfl,by simp [forward,restart]⟩
theorem fixed {s t : State} (st : Step s t) (eq : t.slots=s.slots) :
    ∃h : ℕ,0<h ∧ t.x+1=2^h*s.x ∧ t.u=s.u ∧ t.v=2^h*s.v :=by
  cases st with
  | follow a xp l =>
    obtain ⟨h,hp,hy⟩:=l
    refine ⟨h,hp,hy,rfl,?_⟩
    change (_+1)/_*_=_
    rw [hy,Nat.mul_div_cancel _ xp]
  | start _ pos => change _-1=_ at eq;omega
theorem terminating : WellFounded (fun t s => Step s t) :=by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor;rintro ⟨f,path⟩
  have step (j : ℕ) : Step (f j) (f (j+1)) :=path j
  have mono : Antitone (fun j => (f j).slots) :=antitone_nat_of_succ_le (fun j => (move (step j)).2.2)
  have existsK : ∃k,∃j,(f j).slots=k :=⟨_,0,rfl⟩
  let k:=Nat.find existsK
  obtain ⟨j,start⟩ : ∃j,(f j).slots=k :=Nat.find_spec existsK
  let i:=j+2
  have stable (t : ℕ) : (f (i+t)).slots=k :=by
    apply le_antisymm
    · rw [←start];exact mono (by dsimp [i];omega)
    · exact Nat.find_min' existsK ⟨i+t,rfl⟩
  have data (t : ℕ) :=fixed (step (i+t)) (by rw [show i+t+1=i+(t+1) by omega,stable,stable])
  choose h posH chan sameU denom using data
  let X (t : ℕ):=(f (i+t)).x
  let R (t : ℕ):=residue (f (i+t))
  let U:=(f i).u
  have val (t : ℕ) : (f (i+t)).u=U :=by
    induction t with
    | zero => simp [U]
    | succ t ih => simpa only [←Nat.add_assoc] using (sameU t).trans ih
  have boundX (t : ℕ) : 2≤X t :=by
    have eq : i+t=(i+t-1)+1 :=by dsimp [i];omega
    dsimp [X];rw [eq];exact (move (step (i+t-1))).1.floor
  have oddX (t : ℕ) : Odd (X t) :=by
    let a:=i+t-1
    have eq : a+1=i+t :=by dsimp [i,a];omega
    have prior : (f a).slots=k :=le_antisymm (start ▸ mono (by dsimp [i,a];omega : j≤a)) (Nat.find_min' existsK ⟨a,rfl⟩)
    have z:=fixed (step a) (by rw [eq,stable,prior])
    obtain ⟨l,lp,eqn,_⟩:=z
    have even : 2∣2^l*(f a).x :=dvd_mul_of_dvd_left (dvd_pow_self 2 lp.ne') _
    rw [←eqn,eq] at even
    apply Nat.odd_iff.mpr;dsimp [X];omega
  have used (a b : ℕ) (le : a≤b) : (f a).used∣(f b).used :=by
    induction b,le using Nat.le_induction with
    | base => exact dvd_refl _
    | succ t _ ih => rw [(move (step t)).2.1];exact ih.trans (dvd_mul_right ..)
  have cp (a b : ℕ) (lt : a<b) : (X a).Coprime (X b) :=by
    let m:=i+a-1
    let l:=i+b-1
    have first : m+1=i+a :=by dsimp [m,i];omega
    have last : l+1=i+b :=by dsimp [l,i];omega
    have div : X a∣(f (m+1)).used :=by rw [(move (step m)).2.1,first];exact dvd_mul_left ..
    have big:=div.trans (used _ l (by dsimp [m,l,i];omega))
    have clean:=(move (step l)).1.clean
    rw [last] at clean
    exact clean.symm.coprime_dvd_left big
  have rn (t : ℕ) : (f (i+t)).v+R t=U*X t :=by
    have lo:=(move (step (i+t))).1.proper
    change _<(f (i+t)).u*(f (i+t)).x at lo
    dsimp [R,residue,top,X];rw [←val t];omega
  have rp (t : ℕ) : 0<R t :=Nat.sub_pos_of_lt (move (step (i+t))).1.proper
  have ch (t : ℕ) : X (t+1)+1=2^h t*X t :=by simpa only [X,←Nat.add_assoc] using chan t
  have rc (t : ℕ) : R (t+1)+U=2^h t*R t :=by
    have de : (f (i+(t+1))).v=2^h t*(f (i+t)).v :=by simpa only [←Nat.add_assoc] using denom t
    have n:=rn (t+1);rw [de] at n
    nlinarith only [n,congrArg (fun z : ℕ => 2^h t*z) (rn t),congrArg (fun z : ℕ => U*z) (ch t)]
  have cap (t : ℕ) : R t≤2*(k+1)*U :=by
    have cost:=(move (step (i+t))).1.room
    rw [stable] at cost
    change ((f (i+t+1)).x-1)*R t≤2*(k+1)*((f (i+t)).u*X t) at cost
    rw [val] at cost
    have lt : X t≤(f (i+t+1)).x-1 :=by
      have g:=Nat.mul_le_mul_right (X t) (Nat.le_self_pow (posH t).ne' 2)
      have p:=boundX t;have rel:=chan t;change _=2^h t*X t at rel;omega
    have can : R t*X t≤(2*(k+1)*U)*X t :=by
      calc _=X t*R t :=Nat.mul_comm ..
           _≤_ :=(Nat.mul_le_mul_right (R t) lt).trans cost
           _=_ :=by ring
    exact Nat.le_of_mul_le_mul_right can (by have :=boundX t;omega)
  exact CoprimeChainOrbit.unbounded oddX boundX cp posH ch rp cap rc
theorem finite_next (s : State) : {t | Step s t}.Finite :=by
  let B:=2*(s.slots+1)*top s+2
  let I:=Finset.range B
  apply ((I.image (forward s)∪I.image (restart s)).finite_toSet).subset
  intro t st
  have a:=(move st).1
  have rp : 1≤residue s :=Nat.sub_pos_of_lt a.proper
  have lower:=(Nat.mul_le_mul_left (t.x-1) rp).trans a.room
  have mem : t.x∈I :=mem_range.mpr (by dsimp [B];rw [mul_one] at lower;omega)
  cases st with
  | follow _ _ _ => exact mem_union_left _ (mem_image.mpr ⟨_,mem,rfl⟩)
  | start _ _ => exact mem_union_right _ (mem_image.mpr ⟨_,mem,rfl⟩)
inductive Reach : State → State → Prop
  | here (s) : Reach s s
  | more {s t u} : Step s t → Reach t u → Reach s u
theorem finite (s : State) : {t | Reach s t}.Finite :=by
  induction s using terminating.induction with
  | h s ih =>
    apply ((Set.finite_singleton s).union ((finite_next s).biUnion (fun t ht => ih t ht))).subset
    intro t rt;cases rt with
    | here => exact Or.inl rfl
    | more st rest => exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,st,rest⟩)
#print axioms terminating
#print axioms finite
end UnitaryResearch.CoprimeChainSearch
