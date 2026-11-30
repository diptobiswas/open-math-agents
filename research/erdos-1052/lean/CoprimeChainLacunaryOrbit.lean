import CoprimeChainOrbit
/-! Rational carries cannot stay bounded for a coprime chain with
multipliers separated by at least M/(M-1), where M is their lower bound.
The multipliers need not be powers of one integer. -/
namespace UnitaryResearch.CoprimeChainLacunaryOrbit
set_option maxHeartbeats 1700000
theorem periodic_impossible {x g : ℕ→ℕ} {i P G : ℕ} (pg : 0<P)
    (per : Function.Periodic (fun t => g (i+t)) P) (pos : ∀t,0<g t)
    (cap : ∀t,g t≤G) (large : ∀t,1<x t) (cop : ∀a b,a<b → (x a).Coprime (x b))
    (ch : ∀t,x (t+1)+1=g t*x t) : False :=by
  classical
  let f (t : ℕ):=(x (i+t)).minFac
  have prime t : (f t).Prime :=Nat.minFac_prime (large _).ne'
  have div t : f t∣x (i+t) :=Nat.minFac_dvd _
  have far : ∃a,G<f a :=by
    by_contra! low
    obtain ⟨a,b,ab,same⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=f)
      (fun t => show f t∈Set.Iic G from low t) (Set.finite_Iic G)
    exact (Nat.not_coprime_of_dvd_of_dvd (prime a).one_lt (div a) (same ▸ div b)) (cop (i+a) (i+b) (by omega))
  obtain ⟨a,qa⟩:=far
  let j:=i+a
  let q:=f a
  let : Fact q.Prime:=⟨prime a⟩
  have nz t : (g (j+t):ZMod q)≠0 :=by
    intro zero
    have dv:=(ZMod.natCast_eq_zero_iff _ _).mp zero
    have le:=Nat.le_of_dvd (pos _) dv
    have :=cap (j+t);change G<q at qa;omega
  have p : Function.Periodic (fun t => g (j+t)) P :=by
    intro t;change g ((i+a)+(t+P))=g ((i+a)+t)
    simpa only [Nat.add_assoc] using per (a+t)
  let z (t : ℕ) : ZMod q:=x (j+t)
  have ch' t : z (t+1)+1=(g (j+t):ZMod q)*z t :=by
    dsimp [z];rw [←Nat.add_assoc]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using congrArg (fun n : ℕ => (n:ZMod q)) (ch (j+t))
  obtain ⟨b,c,bc,coll⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=fun t : ℕ => z (t*P))
    (fun _ => Set.mem_univ _) Set.finite_univ
  let L:=(c-b)*P
  have lp : 0<L :=Nat.mul_pos (by omega) pg
  have repeated : Function.Periodic (fun t => g (j+t)) L :=p.nat_mul _
  have back (t : ℕ) : z (t+L)=z t → z L=z 0 :=by
    induction t with
    | zero => simp
    | succ t ih =>
      intro e;apply ih;apply mul_left_cancel₀ (nz t)
      have u:=ch' (t+L)
      rw [show g (j+(t+L))=g (j+t) from repeated t,show t+L+1=(t+1)+L by omega,e,ch'] at u
      exact u.symm
  have hop : b*P+L=c*P :=by dsimp [L];rw [←Nat.add_mul];congr 1;omega
  have e:=back (b*P) (hop ▸ coll.symm)
  have base : z 0=0 :=by simpa only [z,Nat.add_zero] using (ZMod.natCast_eq_zero_iff (x j) q).mpr (div a)
  have dvd : q∣x (j+L) :=(ZMod.natCast_eq_zero_iff _ _).mp (e.trans base)
  exact (Nat.not_coprime_of_dvd_of_dvd (prime a).one_lt (div a) dvd) (cop j (j+L) (by omega))
theorem impossible {x g r : ℕ→ℕ} {D K M : ℕ} (mp : 2≤M)
    (lower : ∀t,M≤g t) (spaced : ∀a b,g a<g b → M*g a≤(M-1)*g b)
    (size : ∀i,1<x i) (cop : ∀i j,i<j → (x i).Coprime (x j))
    (ch : ∀i,x (i+1)+1=g i*x i) (positive : ∀t,0<r t) (cap : ∀t,r t≤K)
    (carry : ∀t,r (t+1)+D=g t*r t) : False :=by
  let w:=M-1
  have mw : M=w+1 :=by dsimp [w];omega
  have wp : 0<w :=by dsimp [w];omega
  have bound (i : ℕ) : w*r i≤D :=by
    by_contra! big
    have grow (t : ℕ) : D+t<w*r (i+t) :=by
      induction t with
      | zero => simpa only [Nat.add_zero] using big
      | succ t ih =>
        have low:=Nat.mul_le_mul_left w (Nat.mul_le_mul_right (r (i+t)) (lower (i+t)))
        have delta:=Nat.mul_le_mul_left w (show D+t+1≤w*r (i+t) by omega)
        have eq:=congrArg (fun z : ℕ => w*z) (carry (i+t))
        rw [mw] at low
        simp only [Nat.add_assoc] at eq
        nlinarith only [low,delta,eq,ih,wp,Nat.le_mul_of_pos_left (t+1) wp]
    have t:=grow (w*K);have a:=Nat.mul_le_mul_left w (cap (i+w*K));omega
  have uniq (a b : ℕ) (eq : r a=r b) : g a=g b :=by
    have no (i j : ℕ) (rr : r i=r j) (lt : g i<g j) : False :=by
      have order:=Nat.mul_le_mul_right (r i) (spaced i j lt)
      change M*g i*r i≤w*g j*r i at order
      rw [Nat.mul_assoc,←carry i,rr,Nat.mul_assoc,←carry j] at order
      have more : M*D<M*(r (i+1)+D) :=Nat.mul_lt_mul_of_pos_left (by have :=positive (i+1);omega) (by omega)
      have up:=bound (j+1)
      rw [mw] at more;rw [mw] at order
      nlinarith only [more,up,order]
    exact le_antisymm (le_of_not_gt (no b a eq.symm)) (le_of_not_gt (no a b eq))
  obtain ⟨a,b,ab,same⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=r)
    (fun i => show r i∈Set.Iic K from cap i) (Set.finite_Iic K)
  have phases (t : ℕ) : r (a+t)=r (b+t) :=by
    induction t with
    | zero => simpa only [Nat.add_zero] using same
    | succ t ih =>
      have eq:=carry (a+t);rw [uniq _ _ ih,ih,←carry (b+t)] at eq
      simpa only [Nat.add_assoc,Nat.add_right_cancel_iff] using eq
  have per : Function.Periodic (fun t => g (a+t)) (b-a) :=by
    intro t;change g (a+(t+(b-a)))=g (a+t);rw [show a+(t+(b-a))=b+t by omega]
    exact (uniq _ _ (phases t)).symm
  have gl i : g i≤K+D :=by
    have grow:=(Nat.le_mul_of_pos_right (g i) (positive i))
    rw [←carry] at grow;have :=cap (i+1);omega
  exact periodic_impossible (by omega : 0<b-a) per (fun i => by have :=lower i;omega) gl size cop ch
#print axioms periodic_impossible
#print axioms impossible
end UnitaryResearch.CoprimeChainLacunaryOrbit
