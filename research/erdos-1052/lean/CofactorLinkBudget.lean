import CofactorCapacity
import CofactorClosedCore
/-! Simultaneously cancelling a matching of exact odd components from
distinct shifts confines all leftover odd factors to the terminal powers. -/
namespace UnitaryResearch.CofactorLinkBudget
open Nat Finset ArithmeticFunction UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
open UnitaryResearch.CofactorClosedCore
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 1500000
def side (n : ℕ) (f : ℕ→ℕ) (p : ℕ) :=oddShift n (f p)/X n p
def remaining (n : ℕ) (U : Finset ℕ) (f : ℕ→ℕ) :=
  (∏p∈U,side n f p)*shifts n (O n\U.image f)
theorem splitMatching {n : ℕ} {U : Finset ℕ} {f : ℕ→ℕ}
    (_un : U⊆O n) (to_ : U.image f⊆O n) (inj : Set.InjOn f (U:Set ℕ))
    (edge : ∀p∈U,X n p∣oddShift n (f p)) :
    cof n=powers n U*remaining n U f ∧ 0<remaining n U f :=by
  have fact p (hp : p∈U) : X n p*side n f p=oddShift n (f p) :=by
    unfold side;rw [Nat.mul_comm,Nat.div_mul_cancel (edge p hp)]
  have used : (∏p∈U,oddShift n (f p))=powers n U*(∏p∈U,side n f p) :=by
    unfold powers;rw [←prod_mul_distrib];exact prod_congr rfl (fun p hp => (fact p hp).symm)
  have partition:=prod_sdiff (f:=oddShift n) to_
  rw [prod_image inj,used] at partition
  have eq : cof n=powers n U*remaining n U f :=by
    unfold remaining shifts;change _=_ at partition;change _=∏p∈O n,oddShift n p at partition
    calc cof n=_ :=partition.symm
         _=_ :=by ring
  exact ⟨eq, by have pos:=positive n;rw [eq] at pos;exact Nat.pos_of_mul_pos_left pos⟩
theorem terminal {n : ℕ} {U : Finset ℕ} {f : ℕ→ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (un : U⊆O n) (to_ : U.image f⊆O n) (inj : Set.InjOn f (U:Set ℕ))
    (edge : ∀p∈U,X n p∣oddShift n (f p)) :
    powers n (O n\U)=(2^n.factorization 2+1)*remaining n U f :=by
  have e:=(splitMatching un to_ inj edge).1
  have all:=decomposition hn
  rw [e,←prod_sdiff (f:=X n) un] at all
  have pos : 0<powers n U :=prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (un hp))).pos _)
  apply Nat.eq_of_mul_eq_mul_right pos
  change (∏p∈O n\U,X n p)*(∏p∈U,X n p)=_
  rw [all];ring
theorem charges {n : ℕ} {U : Finset ℕ} {f : ℕ→ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (un : U⊆O n) (to_ : U.image f⊆O n) (inj : Set.InjOn f (U:Set ℕ))
    (edge : ∀p∈U,X n p∣oddShift n (f p)) :
    (U.filter (fun p => side n f p≠1)).card+
      ((O n\U.image f).filter (fun p => oddShift n p≠1)).card+Ω (2^n.factorization 2+1)
    ≤∑p∈O n\U,n.factorization p :=by
  have eq:=congrArg (fun z => Ω z) (terminal hn un to_ inj edge)
  have sp p (hp : p∈U) : 0<side n f p :=by
    have full:=Nat.div_mul_cancel (edge p hp)
    change side n f p*X n p=oddShift n (f p) at full
    have pos:=shift_pos n (f p);rw [←full] at pos;exact Nat.pos_of_mul_pos_right pos
  have rp:=(splitMatching un to_ inj edge).2
  rw [cardFactors_mul (by positivity) rp.ne'] at eq
  unfold remaining shifts powers at eq
  rw [cardFactors_mul (prod_pos sp).ne' (prod_pos (fun p _ => shift_pos n p)).ne',CofactorCapacity.prod_omega sp] at eq
  rw [CofactorCapacity.prod_omega (fun p _ => shift_pos n p),CofactorCapacity.prod_omega (T:=O n\U) (f:=X n) (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1)).pos _)] at eq
  have exp : (∑p∈O n\U,Ω (X n p))=∑p∈O n\U,n.factorization p :=by
    apply sum_congr rfl;intro p hp;exact cardFactors_apply_prime_pow (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1))
  rw [exp] at eq
  have count (S : Finset ℕ) (g : ℕ→ℕ) (pos : ∀p∈S,0<g p) :
      (S.filter (fun p => g p≠1)).card≤∑p∈S,Ω (g p) :=by
    let V:=S.filter (fun p => g p≠1)
    have le : (∑_p∈V,(1:ℕ))≤∑p∈V,Ω (g p) :=by
      apply sum_le_sum;intro p hp
      have a:=mem_filter.mp hp;have pp:=pos p a.1
      exact cardFactors_pos_iff_one_lt.mpr (by omega)
    have all:=sum_le_sum_of_subset (f:=fun p => Ω (g p)) (show V⊆S from filter_subset ..)
    simpa [V] using le.trans all
  have sa:=count U _ sp
  have sb:=count (O n\U.image f) _ (fun p _ => shift_pos n p)
  omega
#print axioms terminal
#print axioms charges
end UnitaryResearch.CofactorLinkBudget
