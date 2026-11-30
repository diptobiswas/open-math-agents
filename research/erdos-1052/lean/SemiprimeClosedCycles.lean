import SemiprimeRunObstruction
/-! A finite set of odd prime bases greater than three cannot permute
itself by p^e+1 = 2 f(p). -/
namespace UnitaryResearch.SemiprimeClosedCycles
open Nat Finset UnitaryResearch.SemiprimeRunObstruction
set_option maxHeartbeats 1800000
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => p*geom p j+1
theorem sum_rule {p : ℕ} (pos : 0<p) (e : ℕ) : (p-1)*geom p e+1=p^e :=by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom,pow_succ]
    nlinarith only [congrArg (fun z : ℕ => p*z) ih,show p-1+1=p by omega]
theorem empty {T : Finset ℕ} {e f : ℕ→ℕ}
    (pr : ∀p∈T,p.Prime) (big : ∀p∈T,4 ≤ p) (ep : ∀p∈T,0<e p)
    (image : T.image f=T) (inj : Set.InjOn f (T:Set ℕ))
    (eq : ∀p∈T,p^(e p)+1=2*f p) : T=∅ :=by
  have fm (p) (hp : p∈T) : f p∈T :=image ▸ mem_image_of_mem f hp
  let D:=∏p∈T,(p-1)
  have dp : 0<D :=Finset.prod_pos (fun p hp => by have :=big p hp;omega)
  have each (p) (hp : p∈T) : (p-1)*geom p (e p)=2*(f p-1) :=by
    have :=sum_rule (by have :=big p hp;omega : 0<p) (e p)
    have :=eq p hp;have :=big (f p) (fm p hp);omega
  have total : D*(∏p∈T,geom p (e p))=D*2^T.card :=by
    change (∏p∈T,(p-1))*(∏p∈T,geom p (e p))=_
    rw [←prod_mul_distrib,prod_congr rfl each,prod_mul_distrib,prod_const]
    have perm : (∏p∈T,(f p-1))=D :=(prod_image (f:=fun q : ℕ => q-1) inj).symm.trans (by rw [image])
    rw [perm,Nat.mul_comm]
  have pure (p) (hp : p∈T) : geom p (e p)∣2^T.card :=
    (Nat.eq_of_mul_eq_mul_left dp total) ▸ dvd_prod_of_mem (fun q => geom q (e q)) hp
  have shape (p) (hp : p∈T) : e p=1 ∨ e p=2 ∧ ∃h,3≤h ∧ p+1=2^h :=by
    have pg:=big p hp
    have po:=(pr p hp).odd_of_ne_two (by omega)
    have rule:=sum_rule (by omega : 0<p) (e p)
    have small:=small_exponent (by omega : 3≤p) po (by omega : (p-1)*geom p (e p)=p^(e p)-1) (pure p hp)
    have pos:=ep p hp
    by_cases one : e p=1
    · exact Or.inl one
    · have two : e p=2 :=by omega
      obtain ⟨h,_,hpow⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (pure p hp)
      rw [two] at hpow
      simp only [geom,mul_zero,zero_add,mul_one] at hpow
      have high : 3 ≤ h :=by by_contra! lo;interval_cases h <;> norm_num at hpow <;> omega
      exact Or.inr ⟨two,h,high,hpow⟩
  have simple (p) (hp : p∈T) : e p=1 :=by
    rcases shape p hp with one|⟨two,h,high,ph⟩
    · exact one
    · exfalso
      have pg:=big p hp
      have pq:=(pr p hp).odd_of_ne_two (by omega)
      have coeff : 2^h-2=p-1 :=by omega
      have half : 2^(h-1)*2=p+1 :=by rw [←pow_succ,show h-1+1=h by omega,←ph]
      have top : value h (h-1)∈T :=by
        have r:=eq p hp;rw [two] at r
        have ident : f p=value h (h-1) :=by
          unfold value;rw [coeff]
          nlinarith only [r,congrArg (fun z : ℕ => z*(p-1)) half,
            congrArg (fun z : ℕ => p*z) (show p-1+1=p by omega),show p-1+1=p by omega]
        exact ident ▸ fm p hp
      have down (j : ℕ) (inT : value h (j+1)∈T) : value h j∈T :=by
        let x:=value h (j+1)
        have xg:=big x inT
        obtain ⟨z,pz⟩:=pq
        have form : x=1+4*(2^j*z) :=by dsimp [x,value];rw [coeff,show p-1=2*z by omega,pow_succ];ring
        have ex1 : e x=1 :=by
          rcases shape x inT with good|⟨_,b,bigb,bits⟩
          · exact good
          · have dv : 4∣2^b :=pow_dvd_pow 2 (by omega : 2≤b)
            rw [←bits,form] at dv;omega
        have row:=eq x inT
        rw [ex1,pow_one] at row
        nth_rw 1 [form] at row
        have id : f x=value h j :=by dsimp [value];rw [coeff,show p-1=2*z by omega];nlinarith only [row]
        exact id ▸ fm x inT
      have descend (r : ℕ) (rl : r≤h-1) : value h (h-1-r)∈T :=by
        induction r with
        | zero => simpa using top
        | succ r ih =>
          apply down
          rw [show h-1-(r+1)+1=h-1-r by omega]
          exact ih (by omega)
      apply obstruction high
      intro j jl
      have m:=descend (h-1-j) (by omega)
      rw [show h-1-(h-1-j)=j by omega] at m
      exact pr _ m
  by_contra neq
  have live:=Finset.nonempty_iff_ne_empty.mpr neq
  let p:=T.min' live
  have hp : p∈T :=min'_mem ..
  have lo:=min'_le T (f p) (fm p hp)
  have row:=eq p hp;rw [simple p hp,pow_one] at row
  have pg:=big p hp;change p≤f p at lo;omega
#print axioms empty
end UnitaryResearch.SemiprimeClosedCycles
