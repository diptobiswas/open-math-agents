import CofactorWindow
namespace UnitaryResearch.CofactorTripleBudget
open Nat Finset ArithmeticFunction UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorCapacity
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 2200000
theorem budget {n u w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : 3<u) (b : u<w)
    (S : (cof n).primeFactors={3,u,w}) : cof n∣3^n.factorization 3*u^n.factorization u*w^n.factorization w := by
  have le:=(Nat.factorization_le_iff_dvd (positive n).ne' hn.2.ne').mpr (CofactorPairModel.cof_dvd hn)
  have dv:=prod_dvd_prod_of_dvd (s:=(cof n).primeFactors) (fun p => p^(cof n).factorization p) (fun p => p^n.factorization p) (fun p _ => pow_dvd_pow _ (le p))
  rw [←Nat.prod_primeFactors_pow_factorization (positive n).ne',S] at dv
  simpa [Finset.prod_insert,show 3≠u by omega,show u≠w by omega,show 3≠w by omega,Nat.mul_assoc] using dv
theorem localShift {n u w p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : 3<u) (b : u<w)
    (S : (cof n).primeFactors={3,u,w}) (small : w<181) (hp : p∈(cof n).primeFactors) :
    n.factorization p∈((List.range 91).filter (fun e => 0<e ∧ 1+p^e∣(6*u*w)^90)) := by
  have inc q (hq : q∈(cof n).primeFactors) : q≤w := by rw [S] at hq;simp only [mem_insert,mem_singleton] at hq;omega
  have e q (hq : q∈(cof n).primeFactors) : n.factorization q≤90 := by
    have :=CofactorSmooth.cap (CofactorPairModel.base hn hq) (by omega : 3≤w) inc;omega
  have m3 : 3∈(cof n).primeFactors := S ▸ mem_insert_self ..
  have mu : u∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_self ..)
  have mw : w∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
  have op:=CofactorPairModel.base hn hp
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
  have c:=CofactorWindow.scale op
  have pw:=inc p hp
  have iv : CofactorTwoAdic.v n p≤90 := by
    by_contra! hi
    have :=Nat.pow_le_pow_right (by decide : 0<2) (show 8≤CofactorTwoAdic.v n p by omega);omega
  have d:=((dvd_prod_of_mem (oddShift n) op).trans (budget hn a b S)).trans
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 (e _ m3)) (pow_dvd_pow u (e _ mu))) (pow_dvd_pow w (e _ mw)))
  have all:=Nat.mul_dvd_mul (pow_dvd_pow 2 iv) d
  rw [←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow] at all
  have eq:=Nat.ordProj_mul_ordCompl_eq_self (1+X n p) 2
  change 2^CofactorTwoAdic.v n p*oddShift n p=1+p^n.factorization p at eq
  rw [eq,show 2*(3*u*w)=6*u*w by ring] at all
  have pe:=e p hp
  simpa only [List.mem_filter,List.mem_range,decide_eq_true_eq] using
    (show n.factorization p<91 ∧ (0<n.factorization p ∧ 1+p^n.factorization p∣(6*u*w)^90) from ⟨by omega,ep,all⟩)

theorem smallSimple {n u w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a : 3<u) (b : u<w)
    (S : (cof n).primeFactors={3,u,w}) (large : 6*u<w)
    (h3 : n.factorization 3=1) (hu : n.factorization u=1) : n.primeFactors.card≤9 := by
  have mw : w∈(cof n).primeFactors := S ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
  have wp:=Nat.prime_of_mem_primeFactors mw
  have op:=CofactorPairModel.base hn mw
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
  have d:=(dvd_prod_of_mem (oddShift n) op).trans (budget hn a b S)
  rw [h3,hu,pow_one,pow_one] at d
  have co : (oddShift n w).Coprime w := Nat.Coprime.symm (wp.coprime_iff_not_dvd.mpr (fun dv => by
    have z:=dv.trans (Nat.ordCompl_dvd (1+X n w) 2)
    have y : w∣X n w := dvd_pow_self _ (by omega)
    exact wp.not_dvd_one ((Nat.dvd_add_iff_left y).mpr z)))
  have reduced:=co.pow_right (n.factorization w) |>.dvd_of_dvd_mul_right d
  have lim:=Nat.le_of_dvd (show 0<3*u by omega) reduced
  have c:=CofactorWindow.scale op
  have eq:=Nat.ordProj_mul_ordCompl_eq_self (1+X n w) 2
  change 2^CofactorTwoAdic.v n w*oddShift n w=1+w^n.factorization w at eq
  have hw : n.factorization w=1 := by
    by_contra! ne
    have low:=Nat.pow_le_pow_right wp.pos (show 2≤n.factorization w by omega)
    have top:=Nat.mul_le_mul c lim
    nlinarith only [low,top,eq,Nat.mul_le_mul_left w (show 6*u+1≤w by omega),large]
  have pr q (hq : q∈(cof n).primeFactors) : q.Prime ∧ q≠2 := ⟨Nat.prime_of_mem_primeFactors hq,ne_of_mem_erase (CofactorPairModel.base hn hq)⟩
  have z:=(CofactorCatalog.counts hn (cof n).primeFactors pr (S ▸ mem_insert_self ..) (Subset.rfl)).2
  simp [S,h3,hu,hw,show 3≠u by omega,show 3≠w by omega,show u≠w by omega] at z
  omega
#print axioms localShift
#print axioms smallSimple
end UnitaryResearch.CofactorTripleBudget
