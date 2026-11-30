import SemiprimeCoreWidth
/-! A uniform dyadic count and a reciprocal-tail estimate for actual
prime bases, independent of the sizes and exponents of all exceptions. -/
namespace UnitaryResearch.SemiprimePrimeTail
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
set_option maxHeartbeats 1600000
def layer (n t : ℕ) :=(others n).filter (fun p => 2^t  ≤  p-1 ∧ p-1 < 2^(t+1))
def window (n t l : ℕ) :=(others n).filter (fun p => 2^t  ≤  p-1 ∧ p-1 < 2^(t+l))
def weight (p : ℕ) : ℚ :=1/((p:ℚ)-1)
theorem inject {n t : ℕ} : Set.InjOn core (layer n t:Set ℕ) :=by
  have sep {a b : ℕ} (small : a<b) (ap : 1<a) (eq : core a=core b) : 2*(a-1)  ≤  b-1 :=by
    let i:=(a-1).factorization 2
    let j:=(b-1).factorization 2
    have ea:=Nat.ordProj_mul_ordCompl_eq_self (a-1) 2
    have eb:=Nat.ordProj_mul_ordCompl_eq_self (b-1) 2
    change 2^i*core a=a-1 at ea
    change 2^j*core b=b-1 at eb
    rw [eq] at ea
    have lt : i<j :=by by_contra! bad;have :=Nat.mul_le_mul_right (core b) (Nat.pow_le_pow_right (by decide : 0<2) bad);omega
    have le:=Nat.mul_le_mul_right (core b) (Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega))
    rw [pow_succ] at le;nlinarith only [ea,eb,le,congrArg (fun z : ℕ => 2*z) ea]
  intro p hp q hq same
  obtain ⟨op,pl,ph⟩:=mem_filter.mp hp
  obtain ⟨oq,ql,qh⟩:=mem_filter.mp hq
  have power:=Nat.one_le_pow t 2 (by decide)
  rw [pow_succ] at ph qh
  by_contra neq
  rcases lt_or_gt_of_ne neq with s|s
  · have :=sep s (by omega) same;omega
  · have :=sep s (by omega) same.symm;omega
theorem count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    (layer n t).card ≤ (t+1)*(bad n).card :=by
  let V (j : ℕ):=(band n (2^j)).image core
  have sub : (layer n t).image core⊆(range (t+1)).biUnion V :=by
    intro c hc;obtain ⟨p,hp,rfl⟩:=mem_image.mp hc
    obtain ⟨o,_,high⟩:=mem_filter.mp hp
    have pg:=(Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp o).1)).two_le
    have cp : 0<core p :=Nat.ordCompl_pos 2 (by omega)
    let j:=Nat.log 2 (core p)
    have lo : 2^j ≤ core p :=Nat.pow_log_le_self 2 cp.ne'
    have hi : core p<2^(j+1) :=Nat.lt_pow_succ_log_self (by decide) _
    have cb:=Nat.ordCompl_le (p-1) 2
    change core p ≤ p-1 at cb
    have jt : j<t+1 :=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans_lt (cb.trans_lt high))
    rw [pow_succ] at hi
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jt,mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨o,lo⟩,by omega⟩,rfl⟩⟩
  rw [←Finset.card_image_of_injOn (inject (n:=n) (t:=t))]
  have h:=(card_le_card sub).trans (Finset.card_biUnion_le)
  exact h.trans ((sum_le_sum (g:=fun _ => (bad n).card) (fun j _ => distinct hn (pow_pos (by decide) j))).trans_eq (by simp))
theorem level {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    (∑p∈layer n t,weight p) ≤ ((bad n).card:ℚ)*(t+1)/(2:ℚ)^t :=by
  have point p (hp : p∈layer n t) : weight p ≤ 1/(2:ℚ)^t :=by
    have l:=(mem_filter.mp hp).2.1
    have pp:=Nat.one_le_pow t 2 (by decide)
    apply one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^t)
    have v : (2:ℚ)^t+1 ≤ p :=by exact_mod_cast (show 2^t+1 ≤ p by omega)
    linarith
  have q:=sum_le_sum point
  have ct : ((layer n t).card:ℚ) ≤ ((t:ℚ)+1)*(bad n).card :=by exact_mod_cast count hn t
  have mult:=mul_le_mul_of_nonneg_right ct (by positivity : (0:ℚ) ≤ 1/2^t)
  simp only [sum_const,nsmul_eq_mul] at q
  exact q.trans (mult.trans_eq (by ring))
theorem block {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t l : ℕ) :
    (∑p∈window n t l,weight p) ≤ ((bad n).card:ℚ)*(2*t+4)/(2:ℚ)^t :=by
  induction l generalizing t with
  | zero =>
    have empty : window n t 0=∅ :=by
      ext p;simp only [window,mem_filter,add_zero,notMem_empty,iff_false];omega
    rw [empty,sum_empty];positivity
  | succ l ih =>
    have eq : window n t (l+1)=layer n t∪window n (t+1) l :=by
      ext p;simp only [window,layer,mem_filter,mem_union]
      have a:=Nat.pow_le_pow_right (by decide : 0<2) (show t ≤ t+1 by omega)
      have b:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1 ≤ t+(l+1) by omega)
      rw [show t+1+l=t+(l+1) by omega]
      constructor
      · rintro ⟨op,lo,hi⟩
        by_cases cut : p-1<2^(t+1)
        · exact Or.inl ⟨op,lo,cut⟩
        · exact Or.inr ⟨op,by omega,hi⟩
      · rintro (⟨op,lo,hi⟩|⟨op,lo,hi⟩)
        · exact ⟨op,lo,hi.trans_le b⟩
        · exact ⟨op,a.trans lo,hi⟩
    have dis : Disjoint (layer n t) (window n (t+1) l) :=Finset.disjoint_left.mpr
      (fun p h j => (Nat.not_lt_of_ge (mem_filter.mp j).2.1) (mem_filter.mp h).2.2)
    rw [eq,sum_union dis]
    have bound:=add_le_add (level hn t) (ih (t+1))
    apply bound.trans_eq
    push_cast;rw [pow_succ];ring
theorem tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    (∑p∈region n 0 with 2^t ≤ p-1,weight p) ≤ ((bad n).card:ℚ)*(2*t+4)/(2:ℚ)^t :=by
  have eq : (region n 0).filter (fun p => 2^t ≤ p-1)=window n t (n+1) :=by
    ext p;simp only [region,window,mem_filter,zero_le,and_true]
    have upper (o : p∈others n) : p-1<2^(t+(n+1)) :=by
      have le:=Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp o).1))
      have inc:=Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ t+(n+1) by omega)
      have :=Nat.lt_two_pow_self (n:=n);omega
    exact ⟨fun h => ⟨h.1,h.2,upper h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rw [eq];exact block hn t (n+1)
#print axioms count
#print axioms tail
end UnitaryResearch.SemiprimePrimeTail
