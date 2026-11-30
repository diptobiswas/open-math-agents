import SemiprimePathChecker
/-! Natural-number reflection for the finite path certificates. All
rational comparisons are cross-multiplied and odd parts use bounded
division by two. A truncated odd part gives a conservative lower bound. -/
namespace UnitaryResearch.SemiprimeIntegerPath
open Nat UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimePathChecker
set_option maxHeartbeats 1600000

def strip : ℕ→ℕ→ℕ
  | 0,_ => 1
  | k+1,x => if x%2=0 then strip k (x/2) else x

theorem strip_le (k x : ℕ) (xp : 0<x) : strip k x≤ordCompl[2] x :=by
  induction k generalizing x with
  | zero => exact Nat.ordCompl_pos 2 xp.ne'
  | succ k ih =>
    unfold strip;split
    · rename_i div
      have eq : 2*(x/2)=x :=by omega
      have h:=ih (x/2) (by omega)
      have val : ordCompl[2] (2*(x/2))=ordCompl[2] (x/2) :=Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two
      rw [eq] at val;exact h.trans_eq val.symm
    · rename_i div
      exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x Nat.prime_two).mpr (Or.inr (by omega)) |>.symm.le

def stop (N D a b p j : ℕ) : Bool :=
  let c:=strip 32 (jump p j-1)
  decide (6<4*c ∧ a*(4*c)*(700*D)<(699*N)*b*(4*c-6))

def quick (N D : ℕ) : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,a,b => decide (N*b≤a*D)
  | f+1,p,a,b =>
    if N*b≤a*D then true else if 699*N*b≤a*(700*D) then false else
      let visit j:=
        let q:=jump p j
        Bool.not (viable q) || quick N D f q (a*(2*q)) (b*(2*q-1))
      stop N D a b p 0 || (visit 0 && (stop N D a b p 1 || (visit 1 && stop N D a b p 2)))

#print axioms strip_le
end UnitaryResearch.SemiprimeIntegerPath
