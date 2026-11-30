import CoprimeChainLacunaryOrbit
/-! If bounded positive integer quotients accumulate in products with
pointwise bounded odd valuations, eventually every quotient is dyadic. -/
namespace UnitaryResearch.CoprimeChainLocalOrbit
open Nat Finset
set_option maxHeartbeats 1200000
def Limits (f : ℕ→ℕ) (z : ℕ) :=∀p,p.Prime → p≠2 → z.factorization p≤f p
theorem pureTail {g v : ℕ→ℕ} {G : ℕ} {f : ℕ→ℕ} (pos : ∀t,0<g t)
    (vp : ∀t,0<v t) (cap : ∀t,g t≤G) (seq : ∀t,v (t+1)=g t*v t)
    (fixed : ∀t,Limits f (v t)) : ∃i,∀t,g (i+t)=2^(g (i+t)).primeFactorsList.length :=by
  classical
  let P:=(range (G+1)).filter (fun p => p.Prime ∧ p≠2)
  let w (n : ℕ):=∑p∈P,n.factorization p
  let K:=∑p∈P,f p
  have inc t : w (v (t+1))=w (g t)+w (v t) :=by
    unfold w;rw [seq,Nat.factorization_mul (pos t).ne' (vp t).ne']
    simp only [Finsupp.add_apply,sum_add_distrib]
  have wb t : w (v t)≤K :=sum_le_sum (fun p hp => fixed t p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
  have mon : Monotone (fun t => w (v t)) :=monotone_nat_of_le_succ (fun t => by rw [inc];omega)
  have existsD : ∃d,∃t,K-w (v t)=d:=⟨_,0,rfl⟩
  obtain ⟨i,hi⟩:=Nat.find_spec existsD
  have eq (t : ℕ) : w (v (i+t))=w (v i) :=by
    have minimal:=Nat.find_min' existsD (show ∃j,K-w (v j)=K-w (v (i+t)) from ⟨i+t,rfl⟩)
    have lower:=mon (show i ≤ i+t by omega)
    change w (v i)≤w (v (i+t)) at lower
    have li:=wb i;have lt:=wb (i+t);omega
  refine ⟨i,fun t => Nat.eq_prime_pow_of_unique_prime_dvd (pos _).ne' (fun {p} pp dv => ?_)⟩
  by_contra other
  have member : p∈P :=mem_filter.mpr ⟨mem_range.mpr (by have :=(Nat.le_of_dvd (pos _) dv).trans (cap (i+t));omega),pp,other⟩
  have ge:=single_le_sum (f:=fun p => (g (i+t)).factorization p) (fun p _ => Nat.zero_le _) member
  change _≤w (g (i+t)) at ge
  have pp':=pp.factorization_pos_of_dvd (pos _).ne' dv
  have step:=inc (i+t)
  rw [show i+t+1=i+(t+1) by omega,eq,eq] at step
  omega
theorem impossible {x g r v : ℕ→ℕ} {U K : ℕ} {f : ℕ→ℕ}
    (large : ∀t,2≤g t) (size : ∀i,1<x i) (cop : ∀i j,i<j → (x i).Coprime (x j))
    (ch : ∀t,x (t+1)+1=g t*x t) (rp : ∀t,0<r t) (cap : ∀t,r t≤K)
    (rc : ∀t,r (t+1)+U=g t*r t) (vp : ∀t,0<v t) (seq : ∀t,v (t+1)=g t*v t)
    (fixed : ∀t,Limits f (v t)) : False :=by
  have small t : g t≤K+U :=by
    have ge:=Nat.mul_le_mul_left (g t) (show 1≤r t from rp t)
    rw [mul_one,←rc] at ge;have :=cap (t+1);omega
  obtain ⟨i,pure⟩:=pureTail (fun t => lt_of_lt_of_le (by decide : 0<2) (large t)) vp small seq fixed
  apply CoprimeChainLacunaryOrbit.impossible (x:=fun t => x (i+t)) (g:=fun t => g (i+t))
    (r:=fun t => r (i+t)) (M:=2) (D:=U) (by decide) (fun t => large _) _ (fun t => size _) _ _
    (fun t => rp _) (fun t => cap _) _
  · intro a b lt
    dsimp at lt ⊢
    conv at lt => lhs;rw [pure a]
    conv at lt => rhs;rw [pure b]
    have ex : (g (i+a)).primeFactorsList.length<(g (i+b)).primeFactorsList.length :=by
      by_contra! rev
      exact (not_le_of_gt lt) (Nat.pow_le_pow_right (by decide) rev)
    have grow:=Nat.pow_le_pow_right (by decide : 0<2) (show (g (i+a)).primeFactorsList.length+1≤(g (i+b)).primeFactorsList.length by omega)
    rw [pow_succ] at grow
    calc 2*g (i+a)=2*2^(g (i+a)).primeFactorsList.length :=congrArg (2*·) (pure a)
         _≤_ :=by simpa only [Nat.mul_comm 2] using grow
         _=(2-1)*g (i+b) :=by simp [←pure b]
  · intro a b lt;exact cop _ _ (by omega)
  · intro t;simpa only [←Nat.add_assoc] using ch (i+t)
  · intro t;simpa only [←Nat.add_assoc] using rc (i+t)
#print axioms pureTail
#print axioms impossible
end UnitaryResearch.CoprimeChainLocalOrbit
