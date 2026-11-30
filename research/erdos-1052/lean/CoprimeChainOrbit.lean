import Mathlib
/-! A chain x(i+1)+1=2^h(i) x(i) of coprime odd numbers cannot carry
a rational binary remainder of bounded size. -/
namespace UnitaryResearch.CoprimeChainOrbit
set_option maxHeartbeats 1400000
private theorem unique_step {D r u v a b : ℕ} (up : 0<u) (vp : 0<v) (uc : u≤D) (vc : v≤D)
    (left : u+D=2^a*r) (right : v+D=2^b*r) : a=b :=by
  have cannot (i j x y : ℕ) (lt : i<j) (pos : 0<x) (cap : y≤D)
      (p : x+D=2^i*r) (q : y+D=2^j*r) : False :=by
    have l:=Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega))
    rw [pow_succ] at l
    nlinarith only [l,p,q,pos,cap]
  rcases lt_trichotomy a b with l|h|g
  · exact (cannot a b u v l up vc left right).elim
  · exact h
  · exact (cannot b a v u g vp uc right left).elim
theorem impossible {x h r : ℕ → ℕ} {D : ℕ}
    (odd : ∀i,Odd (x i)) (size : ∀i,1<x i) (cop : ∀i j,i<j → (x i).Coprime (x j))
    (chain : ∀i,x (i+1)+1=2^(h i)*x i)
    (positive : ∀i,0<r i) (cap : ∀i,r i≤D) (carry : ∀i,r (i+1)+D=2^(h i)*r i) : False :=by
  obtain ⟨i,j,ij,same⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=r)
    (fun i => show r i∈Set.Iic D from cap i) (Set.finite_Iic D)
  let P:=j-i
  have pp : 0<P :=by dsimp [P];omega
  have jp : i+P=j :=by dsimp [P];omega
  have step (a b : ℕ) (eq : r a=r b) : h a=h b :=by
    apply unique_step (positive (a+1)) (positive (b+1)) (cap (a+1)) (cap (b+1)) (carry a)
    rw [eq];exact carry b
  have phases (k : ℕ) : r (i+k)=r (j+k) :=by
    induction k with
    | zero => simpa using same
    | succ k ih =>
      have l:=carry (i+k)
      rw [step _ _ ih,ih,←carry (j+k)] at l
      simpa only [Nat.add_assoc,Nat.add_right_cancel_iff] using l
  have periodic : Function.Periodic (fun t => h (i+t)) P :=by
    intro k
    change h (i+(k+P))=h (i+k)
    rw [show i+(k+P)=j+k by omega]
    exact (step _ _ (phases k)).symm
  obtain ⟨q,prime,div⟩:=Nat.exists_prime_and_dvd ((size i).ne')
  let : Fact q.Prime:=⟨prime⟩
  have q2 : q≠2 :=fun eq => (odd i).not_two_dvd_nat (eq ▸ div)
  have two : (2:ZMod q)≠0 :=by
    intro z;exact q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp z))
  let z (t : ℕ) : ZMod q:=x (i+t)
  have update t : z (t+1)+1=(2:ZMod q)^h (i+t)*z t :=by
    dsimp [z];rw [←Nat.add_assoc]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun a : ℕ => (a:ZMod q)) (chain (i+t))
  obtain ⟨a,b,ab,collision⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=fun m : ℕ => z (m*P))
    (fun _ => Set.mem_univ _) (Set.finite_univ)
  let L:=(b-a)*P
  have lp : 0<L :=Nat.mul_pos (by omega) pp
  have per : Function.Periodic (fun t => h (i+t)) L :=periodic.nat_mul (b-a)
  have back (t : ℕ) : z (t+L)=z t → z L=z 0 :=by
    induction t with
    | zero => simp
    | succ t ih =>
      intro eq;apply ih
      apply mul_left_cancel₀ (pow_ne_zero (h (i+t)) two)
      have ch:=update (t+L)
      rw [show h (i+(t+L))=h (i+t) from per t,show t+L+1=(t+1)+L by omega,eq,update] at ch
      exact ch.symm
  have hop : a*P+L=b*P :=by dsimp [L];rw [←Nat.add_mul];congr 1;omega
  have start:=back (a*P) (hop ▸ collision.symm)
  have zero : z 0=0 :=by simpa only [z,Nat.add_zero] using (ZMod.natCast_eq_zero_iff (x i) q).mpr div
  have dvd : q∣x (i+L) :=(ZMod.natCast_eq_zero_iff _ _).mp (start.trans zero)
  exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt div dvd) (cop i _ (by omega))
theorem unbounded {x h r : ℕ → ℕ} {D K : ℕ} (odd : ∀i,Odd (x i)) (size : ∀i,1<x i)
    (cop : ∀i j,i<j → (x i).Coprime (x j)) (posH : ∀i,0<h i) (chain : ∀i,x (i+1)+1=2^(h i)*x i)
    (positive : ∀i,0<r i) (cap : ∀i,r i≤K) (carry : ∀i,r (i+1)+D=2^(h i)*r i) : False :=by
  apply impossible odd size cop chain positive _ carry
  intro i;by_contra! high
  have grow (t : ℕ) : D+t<r (i+t) :=by
    induction t with
    | zero => simpa using high
    | succ t ih =>
      have two : 2≤2^h (i+t) :=Nat.le_self_pow (posH _).ne' 2
      have lo:=Nat.mul_le_mul_right (r (i+t)) two
      rw [←carry,Nat.add_assoc] at lo;omega
  have :=grow K;have :=cap (i+K);omega
#print axioms impossible
#print axioms unbounded
end UnitaryResearch.CoprimeChainOrbit
