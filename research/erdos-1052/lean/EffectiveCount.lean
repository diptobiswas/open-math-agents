import Equivalence
import NoSingleRepeat

/-! An explicit denominator bound for a product of unitary abundancy factors.
All inequalities in the proof are over natural numbers. -/
namespace UnitaryResearch.EffectiveCount
open Finset
set_option maxHeartbeats 1400000

private theorem tail_loss (R : Finset ℕ) (f : ℕ → ℕ) (w : ℕ) (lo : ∀ p∈R,w≤1+f p) :
    w*(∏ p∈R,(1+f p)) ≤ w*(∏ p∈R,f p)+R.card*(∏ p∈R,(1+f p)) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert p R out ih =>
    have low := lo p (mem_insert_self _ _)
    have rest := ih (fun q hq => lo q (mem_insert_of_mem hq))
    simp only [prod_insert out,card_insert_of_notMem out]
    calc w*((1+f p)*(∏ q∈R,(1+f q))) = f p*(w*(∏ q∈R,(1+f q)))+w*(∏ q∈R,(1+f q)) := by ring
         _ ≤ f p*(w*(∏ q∈R,f q)+R.card*(∏ q∈R,(1+f q)))+(1+f p)*(∏ q∈R,(1+f q)) :=
           Nat.add_le_add (Nat.mul_le_mul_left _ rest) (Nat.mul_le_mul_right _ low)
         _ ≤ _ := by nlinarith only [Nat.zero_le (R.card*(∏ q∈R,(1+f q)))]

theorem small_next (N A : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p∈N,0<f p) (sub : A⊆N)
    (nonempty : (N\A).Nonempty) (eq : (∏ p∈N,(1+f p))=2*(∏ p∈N,f p)) :
    ∃ p∈N\A, f p≤2*N.card*(∏ q∈A,f q) := by
  classical
  let R := N\A
  let D := ∏ p∈A,f p
  let U := ∏ p∈A,(1+f p)
  let H := ∏ p∈R,f p
  let V := ∏ p∈R,(1+f p)
  have rp p (hp : p∈R) := pos p (mem_sdiff.mp hp).1
  have diff : H<V := prod_lt_prod_of_nonempty rp (fun p _ => by omega) nonempty
  have vp : 0<V := by omega
  have up : 0<U := prod_pos (fun _ _ => by omega)
  have balance : V*U=2*(H*D) := by
    have a := prod_sdiff (f:=f) sub
    have b := prod_sdiff (f:=fun p => 1+f p) sub
    exact b.trans (eq.trans (congrArg (fun z : ℕ => 2*z) a.symm))
  have gap : U+1≤2*D := by
    by_contra! too
    have le : 2*D≤U := by omega
    have bad := Nat.mul_le_mul_left V le
    nlinarith only [bad,balance,Nat.mul_lt_mul_of_pos_right diff (show 0<D from prod_pos (fun p hp => pos p (sub hp)))]
  let w := 2*N.card*D+1
  by_contra! absent
  have loss := tail_loss R f w (fun p hp => by have hh : 2*N.card*D<f p := absent p hp; change 2*N.card*D+1≤1+f p; omega)
  change w*V≤w*H+R.card*V at loss
  have scaled := Nat.mul_le_mul_left (2*D) loss
  have b : (2*D)*H=U*V := by linarith only [balance]
  have bound : (w*(2*D))*V ≤ (w*U+2*D*R.card)*V := by
    calc (w*(2*D))*V ≤ 2*D*(w*H+R.card*V) := by linarith only [scaled]
         _ = w*((2*D)*H)+(2*D*R.card)*V := by ring
         _ = _ := by rw [b]; ring
  have cut := Nat.le_of_mul_le_mul_right bound vp
  have ge := Nat.mul_le_mul_left w gap
  have count : R.card≤N.card := card_le_card sdiff_subset
  have rc := Nat.mul_le_mul_left (2*D) count
  change (2*N.card*D+1)*(2*D)≤(2*N.card*D+1)*U+2*D*R.card at cut
  dsimp [w] at ge
  nlinarith only [ge,cut,rc]

theorem denominator_bound (N : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p∈N,0<f p)
    (eq : (∏ p∈N,(1+f p))=2*(∏ p∈N,f p)) :
    2*N.card*(∏ p∈N,f p) ≤ (2*N.card)^(2^N.card) := by
  classical
  let k := N.card
  have build (i : ℕ) (le : i≤k) : ∃ A⊆N,A.card=i ∧ 2*k*(∏ p∈A,f p) ≤ (2*k)^(2^i) := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨A,sub,sz,bound⟩ := ih (by omega)
      have live : (N\A).Nonempty := by
        by_contra empty
        have rev := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty)
        have := card_le_card rev
        change N.card≤A.card at this
        dsimp [k] at le
        omega
      obtain ⟨p,pr,small⟩ := small_next N A f pos sub live eq
      obtain ⟨mem,out⟩ := mem_sdiff.mp pr
      refine ⟨insert p A,insert_subset_iff.mpr ⟨mem,sub⟩,by rw [card_insert_of_notMem out,sz],?_⟩
      rw [prod_insert out,show 2^(i+1)=2^i*2 by rw [pow_succ],pow_mul,pow_two]
      change f p≤2*k*(∏ q∈A,f q) at small
      calc 2*k*(f p*(∏ q∈A,f q)) = f p*(2*k*(∏ q∈A,f q)) := by ring
           _ ≤ _ := Nat.mul_le_mul (small.trans bound) bound
  obtain ⟨A,sub,sz,bound⟩ := build k le_rfl
  have whole : A=N := eq_of_subset_of_card_le sub (by rw [sz])
  rw [whole] at bound
  exact bound

theorem by_binary {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : n.factorization 2≤B) :
    n≤(2*(B+2))^(2^(B+2)) := by
  let k := n.primeFactors.card
  have cap := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [←Nat.factorization_def _ Nat.prime_two] at cap
  have bound : k≤B+2 := by dsimp [k]; omega
  have pos p (hp : p∈n.primeFactors) := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (n.factorization p)
  have prod := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have full := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have full2 := full.trans (congrArg (fun z : ℕ => 2*z) prod)
  have raw := denominator_bound n.primeFactors (fun p => p^n.factorization p) pos full2
  rw [←prod] at raw
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have kp : 0<k := card_pos.mpr ⟨2,two⟩
  refine (Nat.le_mul_of_pos_left n (by omega : 0<2*k)).trans (raw.trans ?_)
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 bound) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide : 0<2) bound))

#print axioms denominator_bound
#print axioms by_binary
end UnitaryResearch.EffectiveCount
