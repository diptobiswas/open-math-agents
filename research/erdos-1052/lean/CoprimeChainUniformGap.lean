import CoprimeChainGapTransport
/-! All products below a fixed rational target have a uniform gap to it
if their sorted coprime denominators occupy boundedly many divisor chains. -/
namespace UnitaryResearch.CoprimeChainUniformGap
open Nat Finset
open UnitaryResearch.CoprimeChainSearch (State top)
open UnitaryResearch.CoprimeChainDivisorSearch (Reach)
open UnitaryResearch.CoprimeChainLocalCover (Edge Represented)
open UnitaryResearch.CoprimeChainGapTransport (Match transport)
set_option maxHeartbeats 1650000
theorem near {N D : ℕ} (np : 0<N) (dp : 0<D) (k : ℕ) :
    ∃M : ℕ,0<M ∧ ∀A P : ℕ,0<P → Represented A P k P → D*A<N*P →
      2*(N*P-D*A)*M  ≤  N*P → P  ≤  M :=by
  let root : State:=⟨N,D,1,2*k+1,1⟩
  obtain ⟨T,hT⟩:=(CoprimeChainDivisorSearch.finite root).exists_finset
  let M:=1+T.sup (fun s => max (top s) s.used)
  have upper {s : State} (h : Reach root s) : top s  ≤  M ∧ s.used  ≤  M :=by
    have le:=Finset.le_sup (f:=fun s => max (top s) s.used) ((hT s).mpr h)
    have ta:=le_max_left (top s) s.used;have us:=le_max_right (top s) s.used
    change max (top s) s.used  ≤  _ at le;dsimp [M];omega
  refine ⟨M,by dsimp [M];omega,?_⟩
  intro A P pp rep below close
  obtain ⟨v,path,hit⟩:=CofactorDivisorChains.reached pp rep
  have init : Match N D A P (k+1) root ⟨A,P,1,k,1⟩ :=
    ⟨Nat.mul_comm ..,Nat.mul_comm ..,rfl,rfl,by dsimp [root];omega⟩
  obtain ⟨s,re,done⟩:=transport np dp pp below.le close (fun _ hs => (upper hs).1)
    path init (Reach.here root) (by simp)
  rw [←hit,←done];exact (upper re).2
theorem bound {N D : ℕ} (np : 0<N) (dp : 0<D) (k : ℕ) :
    ∃H : ℕ,0<H ∧ ∀A P : ℕ,0<P → Represented A P k P → D*A<N*P →
      N*P  ≤  H*(N*P-D*A) :=by
  obtain ⟨M,mp,ok⟩:=near np dp k
  refine ⟨max (2*M) (N*M),by have :=le_max_left (2*M) (N*M);omega,?_⟩
  intro A P pp rep below
  let delta:=N*P-D*A
  have pos : 1  ≤  delta :=Nat.sub_pos_of_lt below
  by_cases small : 2*delta*M  ≤  N*P
  · have le:=ok A P pp rep below small
    have u:=Nat.mul_le_mul_left N le
    have w:=(Nat.mul_le_mul_right delta (le_max_right (2*M) (N*M)))
    have z:=Nat.mul_le_mul_left (N*M) pos
    rw [mul_one] at z;exact u.trans (z.trans w)
  · have ge : N*P  ≤  2*M*delta :=by rw [Nat.mul_right_comm 2 M delta];omega
    exact ge.trans (Nat.mul_le_mul_right delta (le_max_left ..))
/-- A mass gap applies to every proper sublist of a unitary perfect
representation that is covered by k consecutive blocks, even if its
complement contains arbitrarily many entries. -/
theorem missing (k : ℕ) : ∃H : ℕ,0<H ∧ ∀A P : ℕ,0<P → Represented A P k P →
    A<2*P → (1:ℚ)/H  ≤  1-(A:ℚ)/(2*P) :=by
  obtain ⟨H,hp,ok⟩:=bound (N:=2) (D:=1) (by decide) (by decide) k
  refine ⟨H,hp,?_⟩
  intro A P pp rep lo
  have x:=ok A P pp rep (by simpa using lo)
  simp only [one_mul] at x
  have raw : (((2*P):ℕ):ℚ) ≤ (H:ℚ)*((2*P-A:ℕ):ℚ) :=by exact_mod_cast x
  rw [Nat.cast_sub lo.le,Nat.cast_mul,Nat.cast_ofNat] at raw
  have le : (2:ℚ)*P ≤ (H:ℚ)*(2*P-A) :=raw
  have pq : (0:ℚ)<P :=by exact_mod_cast pp
  have hq : (0:ℚ)<H :=by exact_mod_cast hp
  apply (le_sub_iff_add_le).mpr
  field_simp [hq,show (0:ℚ)<2*P by positivity]
  nlinarith only [le]
theorem mass (k : ℕ) : ∃H : ℕ,0<H ∧ ∀A P : ℕ,0<P → Represented A P k P →
    ∀R : List ℕ,R≠[] → 0<R.prod → 2*P*R.prod=A*CoprimeChainCover.raised R →
    (1:ℚ)/H ≤ CoprimeChainLoss.loss R :=by
  obtain ⟨H,hp,bound⟩:=missing k
  refine ⟨H,hp,?_⟩
  intro A P pp rep R ne _ eq
  have le (L : List ℕ) : L.prod ≤ CoprimeChainCover.raised L :=by
    induction L with
    | nil => rfl
    | cons x xs ih => exact Nat.mul_le_mul (by omega : x ≤ 1+x) ih
  have pos (L : List ℕ) : 0<CoprimeChainCover.raised L :=by
    induction L with
    | nil => decide
    | cons x xs ih => exact Nat.mul_pos (by omega : 0<1+x) ih
  have strict : R.prod<CoprimeChainCover.raised R :=by
    cases R with
    | nil => exact (ne rfl).elim
    | cons x xs => exact (Nat.mul_le_mul_left x (le xs)).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : x<1+x) (pos xs))
  have small : A<2*P :=by
    apply Nat.lt_of_mul_lt_mul_right (a:=CoprimeChainCover.raised R)
    rw [←eq];exact Nat.mul_lt_mul_of_pos_left strict (by omega)
  have pq : (0:ℚ)<P :=by exact_mod_cast pp
  have rq : (0:ℚ)<CoprimeChainCover.raised R :=by exact_mod_cast pos R
  have realEq : (2:ℚ)*P*R.prod=(A:ℚ)*(CoprimeChainCover.raised R:ℚ) :=by exact_mod_cast eq
  have tail : CoprimeChainLoss.remain R=(A:ℚ)/(2*P) :=by
    apply (eq_div_iff (by positivity : (2:ℚ)*P≠0)).mpr
    apply mul_right_cancel₀ rq.ne'
    calc _=(2*P)*(CoprimeChainLoss.remain R*(CoprimeChainCover.raised R:ℚ)) :=by ring
         _=_ :=by rw [show CoprimeChainLoss.remain R*(CoprimeChainCover.raised R:ℚ)=(R.prod:ℚ) from CoprimeChainLoss.exact_num R,realEq]
  have c:=(CoprimeChainLoss.probability R).1
  rw [tail] at c
  linarith only [bound A P pp rep small,c]
#print axioms mass
#print axioms near
#print axioms bound
#print axioms missing
end UnitaryResearch.CoprimeChainUniformGap
