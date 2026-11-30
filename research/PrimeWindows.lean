import OMAStatements.S_mo_388795
import Mathlib.Tactic

set_option maxRecDepth 8000

namespace HardyLittlewoodWindow
open Polynomial
open OMA.S_mo_388795 (C)

/-- Schinzel's hypothesis H restricted to positive quadratic families of negative discriminant. -/
def QuadraticHypothesisH : Prop := ∀ (I : Finset ℕ) (A B D : ℕ → ℕ),
  (∀ i ∈ I, 0 < A i ∧ B i ^ 2 < 4 * A i * D i) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ I, ¬ p ∣ A i*t^2+B i*t+D i) →
  ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ ∀ i ∈ I, (A i*t^2+B i*t+D i).Prime

def offsets : Finset ℕ := {0,4,9,13,16,21,24,25,28,33,36,40,45,48,49}
def lin (i : ℕ) := 22+4*i
def cst (i : ℕ) := ((6+i)^2-(6+i)+4)/2
def Q (i t : ℕ) := 8*t^2+lin i*t+cst i

private theorem discriminants (i : ℕ) (hi : i ∈ offsets) : lin i ^ 2 < 4*8*cst i := by
  have hh : ∀ i ∈ offsets, lin i ^ 2 < 4*8*cst i := by decide
  exact hh i hi

private theorem small (p : ℕ) (hp : p.Prime) (h : p ≤ 30) :
    ∃ t : ℕ, ∀ i ∈ offsets, ¬ p ∣ Q i t := by
  have H : ∀ q : Fin 31, q.val.Prime → ∃ t : Fin 31, ∀ i ∈ offsets, ¬ q.val ∣ Q i t.val := by decide +kernel
  obtain ⟨t,ht⟩ := H ⟨p,by omega⟩ hp
  exact ⟨t.val,ht⟩

private noncomputable def poly (p i : ℕ) : (ZMod p)[X] := Polynomial.C 8 * X^2 + Polynomial.C (lin i : ZMod p)*X + Polynomial.C (cst i : ZMod p)

theorem admissible (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ i ∈ offsets, ¬ p ∣ Q i t := by
  by_cases h : p≤30
  · exact small p hp h
  have : Fact p.Prime := ⟨hp⟩
  have eight : (8 : ZMod p) ≠ 0 := by
    intro hh; have hd : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp hh; have := Nat.le_of_dvd (by decide : 0<8) hd; omega
  have deg (i : ℕ) : (poly p i).natDegree ≤ 2 := by unfold poly; compute_degree
  have nz (i : ℕ) : poly p i ≠ 0 := by
    intro hz
    have hh := congrArg (fun P : (ZMod p)[X] => P.coeff 2) hz
    exact eight (by simpa [poly, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow] using hh)
  let P := ∏ i ∈ offsets, poly p i
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => nz i
  have hdeg : P.natDegree ≤ 30 := calc
    _ ≤ ∑ i ∈ offsets, (poly p i).natDegree := Polynomial.natDegree_prod_le offsets (poly p)
    _ ≤ ∑ _i ∈ offsets, 2 := Finset.sum_le_sum fun i _ => deg i
    _ = 30 := by decide
  have hex : ∃ z : ZMod p, P.eval z ≠ 0 := by
    by_contra! hz
    apply hP
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id hz (by simpa using (show P.natDegree<p by omega))
  obtain ⟨z,hz⟩ := hex
  refine ⟨z.val,fun i hi hbad => hz ?_⟩
  have heval : (poly p i).eval z = 0 := by
    have hc : (Q i z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hbad
    simpa [poly,Q] using hc
  simpa [P,Polynomial.eval_prod] using (Finset.prod_eq_zero hi heval)

private theorem evaluation (t i : ℕ) :
    ((4*t+6+i)^2-(4*t+6+i)+4)/2 = Q i t := by
  have h1 : (4*t+6+i)^2 = 16*t^2 + (48+8*i)*t + (6+i)^2 := by ring
  have h2 : (6+i)≤(6+i)^2 := by nlinarith
  have h3 : (48+8*i)*t=(44+8*i)*t+4*t := by ring
  unfold Q lin cst
  have h4 : 2*((22+4*i)*t)=(44+8*i)*t := by ring
  omega

theorem width_fifty : C 1 50 = 14 := by decide +kernel

theorem frequent_counterwindows (H : QuadraticHypothesisH) (N : ℕ) :
    ∃ a ≥ N, 1 ≤ a ∧ C 1 50 < C a (a+49) := by
  obtain ⟨t,htN,ht⟩ := H offsets (fun _ => 8) lin cst (fun i hi => ⟨by decide,discriminants i hi⟩) admissible N
  let a := 4*t+6
  let values := offsets.image (fun i => a+i)
  have hc : values.card = 15 := by
    change (offsets.image _).card = 15
    rw [Finset.card_image_of_injective _ (fun x y (eq : a+x=a+y) => by omega)]
    decide
  have hsub : values ⊆ (Finset.Icc a (a+49)).filter (fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hb : ∀ i ∈ offsets, i≤49 := by decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by have := hb i hi; omega⟩,by rw [show a=4*t+6 by rfl,evaluation]; exact ht i hi⟩
  have extra : 15≤C a (a+49) := hc ▸ Finset.card_le_card hsub
  exact ⟨a, by dsimp [a]; omega, by dsimp [a]; omega, by rw [width_fifty]; omega⟩

theorem conditional_refutation (H : QuadraticHypothesisH) : ¬ type_of% @OMA.S_mo_388795.main := by
  intro claimed
  obtain ⟨a,_,ha,h⟩ := frequent_counterwindows H 1
  have hb := claimed a (a+49) ha (by omega)
  rw [show a+49-a+1=50 by omega] at hb
  omega

end HardyLittlewoodWindow
