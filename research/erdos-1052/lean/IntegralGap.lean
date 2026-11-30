import Mathlib
/-! An explicit integral gap bound for products of factors (1+1/q).
After a prefix of denominator D, the next denominator is at most twice
D times the number of remaining factors. -/
namespace UnitaryResearch.IntegralGap
set_option maxHeartbeats 1900000
def raised (L : List ℕ) := (L.map (fun q => q+1)).prod
theorem raised_pos (L : List ℕ) : 0<raised L := by
  induction L with
  | nil => decide
  | cons q L ih => exact Nat.mul_pos (Nat.succ_pos q) ih
theorem monotone (L : List ℕ) : L.prod≤raised L := by
  induction L with
  | nil => decide
  | cons q L ih => exact Nat.mul_le_mul (Nat.le_succ q) ih
theorem strict (q : ℕ) (L : List ℕ) : (q::L).prod<raised (q::L) := by
  change q*L.prod<(q+1)*raised L
  exact (Nat.mul_le_mul_left q (monotone L)).trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q) (raised_pos L))
theorem loss (L : List ℕ) (q : ℕ) (lo : ∀ x∈L,q≤x) :
    (q+1)*raised L≤(q+1)*L.prod+L.length*raised L := by
  induction L with
  | nil => simp [raised]
  | cons x L ih =>
    have less:=lo x List.mem_cons_self
    have prev := ih (fun z hz => lo z (List.mem_cons_of_mem _ hz))
    change (q+1)*((x+1)*raised L)≤(q+1)*(x*L.prod)+(L.length+1)*((x+1)*raised L)
    nlinarith only [Nat.mul_le_mul_left x prev,Nat.mul_le_mul_right (raised L) less,Nat.zero_le (L.length*raised L)]
theorem next {A D q : ℕ} {L : List ℕ} (pd : 0<D) (lo : ∀ x∈L,q≤x)
    (eq : A*raised (q::L)=2*D*(q::L).prod) : q+1≤2*D*(q::L).length := by
  let S:=q::L
  have pp : 0<raised S:=raised_pos S
  have full : A<2*D := by
    apply (Nat.mul_lt_mul_right pp).mp
    exact eq ▸ Nat.mul_lt_mul_of_pos_left (strict q L) (by omega : 0<2*D)
  have mass:=loss S q (fun x hx => by rcases List.mem_cons.mp hx with rfl|rest;exact le_rfl;exact lo x rest)
  have scaled := Nat.mul_le_mul_left (2*D) mass
  have back : (2*D)*S.prod=A*raised S := eq.symm
  have cancel : (q+1)*(2*D)≤(q+1)*A+S.length*(2*D) := by
    apply Nat.le_of_mul_le_mul_right _ pp
    nlinarith only [scaled,congrArg (fun z : ℕ => (q+1)*z) back]
  have step:=Nat.mul_le_mul_left (q+1) (show A+1≤2*D by omega)
  change q+1≤2*D*S.length
  nlinarith only [step,cancel]
theorem iter {A D K : ℕ} (L : List ℕ) (sort : L.Pairwise (·≤·)) (positive : ∀ q∈L,0<q)
    (pd : 0<D) (pk : 0<K) (cap : L.length≤K) (eq : A*raised L=2*D*L.prod) :
    (2*K)*(D*L.prod)≤((2*K)*D)^(2^L.length) := by
  induction L generalizing A D with
  | nil => simp
  | cons q L ih =>
    obtain ⟨low,sorted⟩:=List.pairwise_cons.mp sort
    have pq:=positive q List.mem_cons_self
    have small:=(next pd low eq).trans (Nat.mul_le_mul_left (2*D) cap)
    have ne : (A*(q+1))*raised L=2*(D*q)*L.prod := by
      change A*((q+1)*raised L)=2*D*(q*L.prod) at eq
      linear_combination eq
    have later:=ih sorted (fun z hz => positive z (List.mem_cons_of_mem _ hz)) (Nat.mul_pos pd pq) (by simpa using (show L.length≤K by simpa using (Nat.le_succ L.length).trans cap)) ne
    have point : (2*K)*(D*q)≤((2*K)*D)^2 := by
      have aux : q≤(2*K)*D := by nlinarith only [small]
      nlinarith only [Nat.mul_le_mul_left ((2*K)*D) aux]
    have total:=later.trans (Nat.pow_le_pow_left point _)
    rw [←pow_mul] at total
    simpa only [List.prod_cons,List.length_cons,pow_succ 2 L.length,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using total
#print axioms iter
end UnitaryResearch.IntegralGap
