import CoprimeChainLacunaryOrbit
/-! A bounded carry becomes deterministic backwards. The previous normalized
carry is coprime to a fixed multiple of every future multiplier. -/
namespace UnitaryResearch.CoprimeChainReverseOrbit
open Nat Finset Function
set_option maxHeartbeats 2100000
theorem dividesLater {g v : ℕ→ℕ} (vs : ∀t,v (t+1)=g t*v t) {a b : ℕ} (ab : a ≤ b) : v a∣v b :=by
  induction b,ab using Nat.le_induction with
  | base => exact dvd_refl _
  | succ t _ ih => exact ih.trans ((vs t) ▸ dvd_mul_left ..)
theorem absorb {g v : ℕ→ℕ} {G : ℕ} (vs : ∀t,v (t+1)=g t*v t) (bound : ∀t,g t ≤ G) :
    ∃j,∀t,g (j+t)∣v j :=by
  classical
  have seen (m : ℕ) : ∃w,∀t,g t=m → m∣v w :=by
    by_cases h : ∃i,g i=m
    · obtain ⟨i,hi⟩:=h
      exact ⟨i+1,fun _ _ => by rw [vs,hi];exact dvd_mul_right ..⟩
    · exact ⟨0,fun t e => (h ⟨t,e⟩).elim⟩
  choose w hit using seen
  let j:=(range (G+1)).sup w
  refine ⟨j,fun t => (hit (g (j+t)) (j+t) rfl).trans (dividesLater vs ?_)⟩
  exact le_sup (f:=w) (mem_range.mpr (by have :=bound (j+t);omega))
theorem clean {x : ℕ→ℕ} (cop : ∀a b,a<b → (x a).Coprime (x b)) {Q : ℕ} (qp : 0<Q) :
    ∃j,∀t,Q.Coprime (x (j+t)) :=by
  classical
  have gone (p : ℕ) : ∃w,∀t,w ≤ t → p.Prime → ¬p∣x t :=by
    by_cases h : ∃i,p∣x i
    · obtain ⟨i,hi⟩:=h
      exact ⟨i+1,fun t le pp ht => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt hi ht) (cop i t (by omega))⟩
    · exact ⟨0,fun t _ _ ht => h ⟨t,ht⟩⟩
  choose w hit using gone
  let j:=Q.primeFactors.sup w
  refine ⟨j,fun t => ?_⟩
  by_contra no
  obtain ⟨p,pp,d,h⟩:=Nat.Prime.not_coprime_iff_dvd.mp no
  have le : w p ≤ j :=le_sup (f:=w) (Nat.mem_primeFactors.mpr ⟨pp,d,qp.ne'⟩)
  exact hit p _ (by omega) pp h
theorem reversePeriodic {r : ℕ→ℕ} {K : ℕ} (cap : ∀t,r t ≤ K)
    (back : ∀a b,r (a+1)=r (b+1) → r a=r b) :
    ∃P : ℕ,0<P ∧ Periodic r P :=by
  classical
  let R (t : ℕ) : Fin (K+1):=⟨r t,by have :=cap t;omega⟩
  let F (u : Fin (K+1)):=if h : ∃t,R (t+1)=u then R (Classical.choose h) else u
  have rev t : F (R (t+1))=R t :=by
    have e : ∃a,R (a+1)=R (t+1) :=⟨t,rfl⟩
    simp only [F,dif_pos e]
    exact Fin.ext (back _ _ (congrArg Fin.val (Classical.choose_spec e)))
  have it (j t : ℕ) : F^[j] (R (t+j))=R t :=by
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply,←Nat.add_assoc,rev,ih]
  obtain ⟨a,b,ab,same⟩:=Set.Finite.exists_lt_map_eq_of_forall_mem (f:=fun n : ℕ => F^[n])
    (fun _ => Set.mem_univ _) (Set.finite_univ)
  refine ⟨b-a,by omega,fun t => ?_⟩
  refine congrArg Fin.val (show R (t+(b-a))=R t from ?_)
  calc _=F^[a] (R (t+(b-a)+a)) :=(it a _).symm
       _=F^[b] (R (t+b)) :=by rw [same,show t+(b-a)+a=t+b by omega]
       _=_ :=it b t
theorem impossible {g x r v : ℕ→ℕ} {U K : ℕ} (up : 0<U)
    (pos : ∀t,2 ≤ g t) (size : ∀t,1<x t) (cop : ∀a b,a<b → (x a).Coprime (x b))
    (ch : ∀t,x (t+1)+1=g t*x t) (rp : ∀t,0<r t) (cap : ∀t,r t ≤ K)
    (rc : ∀t,r (t+1)+U=g t*r t) (vp : ∀t,0<v t) (vs : ∀t,v (t+1)=g t*v t)
    (balance : ∀t,v t+r t=U*x t) : False :=by
  classical
  have bound t : g t ≤ K+U :=by
    have ge:=Nat.mul_le_mul_left (g t) (show 1 ≤ r t from rp t)
    rw [mul_one,←rc] at ge;have :=cap (t+1);omega
  let d (t : ℕ):=U.gcd (v t)
  have dpos t : 0<d t :=Nat.gcd_pos_of_pos_left _ up
  have dub t : d t ≤ U :=Nat.le_of_dvd up (Nat.gcd_dvd_left ..)
  have inc (a b : ℕ) (ab : a ≤ b) : d a ≤ d b :=by
    apply Nat.le_of_dvd (dpos b)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (dividesLater vs ab))
  have existsD : ∃z,∃t,U-d t=z :=⟨_,0,rfl⟩
  obtain ⟨i,mn⟩:=Nat.find_spec existsD
  have stable t : d (i+t)=d i :=by
    have low:=Nat.find_min' existsD (show ∃j,U-d j=U-d (i+t) from ⟨_,rfl⟩)
    have ge:=inc i (i+t) (by omega);have :=dub (i+t);have :=dub i;omega
  let D:=d i
  let A:=U/D
  let W (t : ℕ):=v (i+t)/D
  let Z (t : ℕ):=r (i+t)/D
  have du : D∣U :=Nat.gcd_dvd_left ..
  have dv (t : ℕ) : D∣v (i+t) :=(Nat.gcd_dvd_right ..).trans (dividesLater vs (show i  ≤  i+t by omega))
  have dr (t : ℕ) : D∣r (i+t) :=(Nat.dvd_add_right (dv t)).mp ((balance _) ▸ dvd_mul_of_dvd_left du _)
  have we (t : ℕ) : W t*D=v (i+t) :=Nat.div_mul_cancel (dv t)
  have ze (t : ℕ) : Z t*D=r (i+t) :=Nat.div_mul_cancel (dr t)
  have ae : A*D=U :=Nat.div_mul_cancel du
  have wseq t : W (t+1)=g (i+t)*W t :=by
    apply Nat.eq_of_mul_eq_mul_right (dpos i)
    rw [we,Nat.mul_assoc,we,←Nat.add_assoc,vs]
  have normbal t : W t+Z t=A*x (i+t) :=by
    apply Nat.eq_of_mul_eq_mul_right (dpos i)
    rw [Nat.add_mul,we,ze,balance,show A*x (i+t)*D=A*D*x (i+t) by ring,ae]
  obtain ⟨j,has⟩:=absorb wseq (fun t => bound (i+t))
  let Q:=W j
  have qp : 0<Q :=by by_contra! bad;have w:=we j;rw [show W j=0 by change W j ≤ 0 at bad;omega,zero_mul] at w;have :=vp (i+j);omega
  have ac : Q.Coprime A :=by
    have h:=Nat.coprime_div_gcd_div_gcd (m:=U) (n:=v (i+j)) (dpos (i+j))
    change (U/d (i+j)).Coprime (v (i+j)/d (i+j)) at h
    rw [stable] at h;exact h.symm
  obtain ⟨l,clear⟩:=clean (x:=fun t => x (i+(j+t))) (fun a b h => cop _ _ (by omega)) qp
  let I:=i+(j+l)
  have gi (t : ℕ) : g (I+t)∣Q :=by simpa [I,Nat.add_assoc] using has (l+t)
  have zi (t : ℕ) : Q.Coprime (Z (j+(l+t))) :=by
    have wdiv : Q∣W (j+(l+t)) :=dividesLater wseq (by omega)
    apply (Nat.coprime_add_iff_right wdiv).mp
    rw [normbal]
    exact ac.mul_right (clear t)
  have back (a b : ℕ) (same : r (I+(a+1))=r (I+(b+1))) : g (I+a)=g (I+b) ∧ r (I+a)=r (I+b) :=by
    have raw : g (I+a)*r (I+a)=g (I+b)*r (I+b) :=by
      rw [←rc,←rc];simp only [Nat.add_assoc];simpa only [Nat.add_assoc] using congrArg (·+U) same
    have scaled : g (I+a)*Z (j+(l+a))=g (I+b)*Z (j+(l+b)) :=by
      apply Nat.eq_of_mul_eq_mul_right (dpos i)
      rw [Nat.mul_assoc,ze,Nat.mul_assoc,ze];simpa [I,Nat.add_assoc] using raw
    have div (s t : ℕ) (e : g (I+s)*Z (j+(l+s))=g (I+t)*Z (j+(l+t))) : g (I+s)∣g (I+t) :=by
      have cc:=(zi t).coprime_dvd_left (gi s)
      exact cc.dvd_of_dvd_mul_right (e ▸ dvd_mul_right ..)
    have eq:=Nat.dvd_antisymm (div a b scaled) (div b a scaled.symm)
    exact ⟨eq,Nat.eq_of_mul_eq_mul_left (by have :=pos (I+b);omega) (eq ▸ raw)⟩
  obtain ⟨P,pp,per⟩:=reversePeriodic (r:=fun t => r (I+t)) (fun t => cap _) (fun a b h => (back a b h).2)
  have pg : Periodic (fun t => g (I+t)) P :=by
    intro t
    apply (back (t+P) t ?_).1
    simpa only [show t+P+1=t+1+P by omega] using per (t+1)
  exact CoprimeChainLacunaryOrbit.periodic_impossible pp pg (fun t => (by have :=pos t;omega)) bound size cop ch
#print axioms impossible
end UnitaryResearch.CoprimeChainReverseOrbit
