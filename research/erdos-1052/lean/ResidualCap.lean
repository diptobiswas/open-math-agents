import ResidualState
/-! Mandatory prime powers give an exact product bound on the unselected components. -/
namespace UnitaryResearch.ResidualState
open Finset
set_option maxHeartbeats 1000000

def w (q : ℕ) : ℚ := ((q:ℚ)+1)/q
def wt (S : Finset ℕ) := ∏ q∈S,w q
def lower (h : ℕ) (x : ℕ×ℕ) := x.1^(max x.2 (Nat.clog x.1 h))
def targets (L : List (ℕ×ℕ)) (v : ℕ) : Prop :=
  ∀ x∈L, Nat.Prime x.1 ∧ 0<x.2 ∧ x.1^x.2∣v
instance (L : List (ℕ×ℕ)) (v : ℕ) : Decidable (targets L v) :=
  inferInstanceAs (Decidable (∀ x∈L, Nat.Prime x.1 ∧ 0<x.2 ∧ x.1^x.2∣v))

private theorem wpos {q : ℕ} (hq : 0<q) : 0<w q := by unfold w; positivity

private theorem wmono {u v : ℕ} (hu : 0<u) (le : u≤v) : w v ≤ w u := by
  have hv : 0<v := by omega
  unfold w
  apply (div_le_div_iff₀ (by exact_mod_cast hv) (by exact_mod_cast hu)).mpr
  have hl : (u:ℚ)≤v := by exact_mod_cast le
  linarith

theorem reserve (S : Finset ℕ) (L : List (ℕ×ℕ)) (h : ℕ) (hp : 0<h)
    (flo : ∀ q∈S,h≤q) (bas : ∀ q∈S,IsPrimePow q)
    (cop : ∀ q∈S,∀ r∈S,q≠r → q.Coprime r)
    (dis : L.Pairwise (fun a b => a.1≠b.1)) (need : targets L (bottom S)) :
    L.length≤S.card ∧ wt S≤w h^(S.card-L.length)*(L.map (fun x => w (lower h x))).prod := by
  induction L generalizing S with
  | nil =>
    refine ⟨by simp,?_⟩
    simpa [wt] using prod_le_prod (s:=S) (f:=w) (g:=fun _ => w h)
      (fun q hq => (wpos (hp.trans_le (flo q hq))).le) (fun q hq => wmono hp (flo q hq))
  | cons x xs ih =>
    obtain ⟨px,xe,dx⟩ := need x (by simp)
    have hit : x.1∣bottom S := (dvd_pow_self x.1 xe.ne').trans dx
    obtain ⟨q,hq,dq⟩ := (px.prime.dvd_finsetProd_iff _).mp hit
    obtain ⟨p,k,pr,kp,eq⟩ := bas q hq
    have pb : x.1=p := (Nat.prime_dvd_prime_iff_eq px (Nat.prime_iff.mpr pr)).mp
      (px.dvd_of_dvd_pow (eq ▸ dq))
    have qe : q=x.1^k := pb ▸ eq.symm
    let R := S.erase q
    have parts : bottom S=q*bottom R := (mul_prod_erase S id hq).symm
    have filt : x.1.Coprime (bottom R) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (cop q hq r (mem_of_mem_erase hr) (ne_of_mem_erase hr).symm).coprime_dvd_left dq
    have divq : x.1^x.2∣q := (filt.pow_left _).dvd_of_dvd_mul_right (parts ▸ dx)
    have ex : x.2≤k := (Nat.pow_le_pow_iff_right px.one_lt).mp (Nat.le_of_dvd (pow_pos px.pos _) (qe ▸ divq))
    have lc : Nat.clog x.1 h≤k := (Nat.clog_le_iff_le_pow px.one_lt).mpr (qe ▸ flo q hq)
    have small : lower h x≤q := qe ▸ Nat.pow_le_pow_right px.pos (max_le ex lc)
    have rem : targets xs (bottom R) := by
      intro y hy
      obtain ⟨py,yp,div⟩ := need y (by simp [hy])
      have ne : x.1≠y.1 := (List.pairwise_cons.mp dis).1 y hy
      have cr : (y.1^y.2).Coprime q := by
        rw [qe]
        exact (((Nat.coprime_primes py px).mpr ne.symm).pow_left _).pow_right _
      exact ⟨py,yp,cr.dvd_of_dvd_mul_left (parts ▸ div)⟩
    obtain ⟨cnt,ub⟩ := ih R (fun _ hr => flo _ (mem_of_mem_erase hr))
      (fun _ hr => bas _ (mem_of_mem_erase hr))
      (fun _ hr _ hs => cop _ (mem_of_mem_erase hr) _ (mem_of_mem_erase hs))
      (List.pairwise_cons.mp dis).2 rem
    have rc : R.card+1=S.card := card_erase_add_one hq
    have sz : S.card-(x::xs).length=R.card-xs.length := by simp only [List.length_cons]; omega
    have lowerpos : 0<lower h x := pow_pos px.pos _
    have nz : 0≤wt R := prod_nonneg (fun r hr => (wpos (hp.trans_le (flo r (mem_of_mem_erase hr)))).le)
    refine ⟨by simp only [List.length_cons]; omega,?_⟩
    rw [show wt S=w q*wt R from (mul_prod_erase S w hq).symm,sz,List.map_cons,List.prod_cons]
    exact (mul_le_mul (wmono lowerpos small) ub nz (wpos lowerpos).le).trans_eq (by ring)

theorem ratio {S N D t U} (st : State S N D t U) : wt S=(N:ℚ)/D := by
  have eq : (D:ℚ)*(top S:ℕ)=(N:ℚ)*(bottom S:ℕ) := by exact_mod_cast st.eqn
  have wp : wt S=(top S:ℕ)/(bottom S:ℕ) := by
    simp only [wt,w,top,bottom,Nat.cast_prod,Nat.cast_add,Nat.cast_one,prod_div_distrib]
  rw [wp]
  apply (div_eq_div_iff (by exact_mod_cast (positive st).ne') (by exact_mod_cast st.den.ne')).mpr
  linarith

theorem cutoff {S N D t U b h} (st : State S N D t U) (h0 : 0<h) (cap : ¬2^(b+1)∣N)
    (L : List (ℕ×ℕ)) (dis : L.Pairwise (fun a b => a.1≠b.1)) (need : targets L D)
    (gap : w h^(b-L.length)*(L.map (fun x => w (lower h x))).prod<(N:ℚ)/D) :
    ∃ q∈S,q<h := by
  by_contra! no
  have all : targets L (bottom S) := fun x hx =>
    ⟨(need x hx).1,(need x hx).2.1,(need x hx).2.2.trans (demand st)⟩
  obtain ⟨_,ub⟩ := reserve S L h h0 no (fun q hq => (st.basic q hq).2.1) st.pairwise dis all
  have one : 1≤w h := by
    unfold w
    apply (one_le_div (by exact_mod_cast h0)).mpr
    linarith
  have nonneg : 0≤(L.map (fun x => w (lower h x))).prod := by
    apply List.prod_nonneg
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact (wpos (pow_pos (need x hx).1.pos _)).le
  rw [ratio st] at ub
  exact gap.not_ge (ub.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one (Nat.sub_le_sub_right (budget st cap) _)) nonneg))

theorem too_many {S N D t U b} (st : State S N D t U) (cap : ¬2^(b+1)∣N)
    (L : List (ℕ×ℕ)) (dis : L.Pairwise (fun a b => a.1≠b.1)) (need : targets L D)
    (many : b<L.length) : False := by
  have all : targets L (bottom S) := fun x hx =>
    ⟨(need x hx).1,(need x hx).2.1,(need x hx).2.2.trans (demand st)⟩
  have sz := (reserve S L 1 (by decide) (fun q hq => by have := (st.basic q hq).2.2; omega)
    (fun q hq => (st.basic q hq).2.1) st.pairwise dis all).1
  exact many.not_ge (sz.trans (budget st cap))

#print axioms cutoff
#print axioms too_many
end UnitaryResearch.ResidualState
