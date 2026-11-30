import SquarefreeWitnessCount
/-! A prime outside the exponent occurs in just one cyclotomic factor,
so its exact binary valuation is preserved. -/
namespace UnitaryResearch.CyclotomicValuation
open Finset Polynomial UnitaryResearch.SquarefreeCyclotomic
set_option maxHeartbeats 2200000
noncomputable def value (j : ℕ) := ((cyclotomic j ℤ).eval 2).natAbs
theorem value_int (j : ℕ) : (value j:ℤ)=(cyclotomic j ℤ).eval 2 :=
  (Int.natCast_natAbs _).trans (abs_of_nonneg ((cyclotomic_pos' j (by decide : (1:ℤ)<2)).le))
theorem value_pos (j : ℕ) : 0<value j := by
  have h:=cyclotomic_pos' j (by decide : (1:ℤ)<2)
  rw [←value_int] at h
  exact_mod_cast h

theorem product {m : ℕ} (mp : 0< m) : (∏ j∈m.divisors,value j)=2^m-1 := by
  have eq:=congrArg (fun f : ℤ[X] => f.eval 2) (prod_cyclotomic_eq_X_pow_sub_one mp ℤ)
  change (∏ j∈m.divisors,cyclotomic j ℤ).eval 2=_ at eq
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at eq
  simp_rw [←value_int] at eq
  have eq2 : (∏ j∈m.divisors,value j)+1=2^m := by
    exact_mod_cast (show (∏ j∈m.divisors,(value j:ℤ))+1=(2:ℤ)^m by linarith only [eq])
  omega

theorem one_index {m p j : ℕ} (pp : p.Prime) (away : ¬p∣m) (jd : j∣m) (dv : p∣value j) :
    orderOf (2:ZMod p)=j := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : NeZero (j:ZMod p) := ⟨fun z => away (((ZMod.natCast_eq_zero_iff _ _).mp z).trans jd)⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have ee : (value j:ZMod p)=(cyclotomic j (ZMod p)).eval 2 := by
    rw [←cast_eval,←value_int,Int.cast_natCast]
  rw [ee] at z
  exact (isRoot_cyclotomic_iff.mp z).eq_orderOf.symm

theorem exact {a p : ℕ} {S : Finset ℕ} (od : Odd a) (good : ∀ r∈S,r.Prime ∧ r≠2)
    (dd : d S∣a) (pp : p.Prime) (pm : p%8=3) (away : ¬p∣a) (pd : p∣layer S) :
    (2^a+1).factorization p=(layer S).factorization p := by
  have pn : p≠2 := by omega
  have mpos : 0<2*a := by have := od.pos; omega
  have skip : ¬p∣2*a := fun h => (pp.dvd_mul.mp h).elim
    (fun dv => pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)) away
  have sub : 2*d S∣2*a := Nat.mul_dvd_mul_left 2 dd
  have val : layer S=value (2*d S) := rfl
  have ord := one_index pp skip sub (val ▸ pd)
  have atval := congrArg (fun z : ℕ => z.factorization p) (product mpos)
  change (∏ j∈(2*a).divisors,value j).factorization p=(2^(2*a)-1).factorization p at atval
  rw [Nat.factorization_prod (fun j _ => (value_pos j).ne'),Finsupp.finsetSum_apply,
      sum_eq_single (2*d S)] at atval
  · have powpos : 0<2^a := by positivity
    have gt : 1<2^a := Nat.one_lt_pow od.pos.ne' (by decide)
    have eq : 2^(2*a)-1=(2^a-1)*(2^a+1) := by
      rw [Nat.two_mul,pow_add]
      have h : 2^a-1+1=2^a := by omega
      have z : (2^a-1)*(2^a+1)+1=2^a*2^a := by nlinarith only [h,congrArg (fun k => k*(2^a)) h]
      omega
    have plus := BinaryLayers.seed_lift od dd (CyclotomicOrders.seed good pp pd)
    have minus : ¬p∣2^a-1 := by
      intro md
      have diff := Nat.dvd_sub plus md
      have eq' : (2^a+1)-(2^a-1)=2 := by omega
      exact pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (eq' ▸ diff))
    rw [eq,Nat.factorization_mul (by omega) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd minus,zero_add] at atval
    exact atval.symm
  · intro j hj ne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    exact ne ((one_index pp skip (Nat.dvd_of_mem_divisors hj) d).symm.trans ord)
  · intro out
    exact (out (Nat.mem_divisors.mpr ⟨sub,mpos.ne'⟩)).elim

#print axioms exact
end UnitaryResearch.CyclotomicValuation
