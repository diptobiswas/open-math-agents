import CofactorOutsideBudget
import ExpansionBound
/-! An odd subset closed under prime factors of its shifts has a rational
abundancy with power-of-two numerator. Its binary cost bounds every exact
component in the subset, and all valuations that enter from outside. -/
namespace UnitaryResearch.CofactorClosedCore
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance UnitaryResearch.CofactorTwoAdic
set_option maxHeartbeats 1600000
def bits (n : ℕ) (Y : Finset ℕ) :=∑i∈Y,v n i
def powers (n : ℕ) (Y : Finset ℕ) :=∏i∈Y,X n i
def shifts (n : ℕ) (Y : Finset ℕ) :=∏i∈Y,oddShift n i
def sends (n : ℕ) (Y B : Finset ℕ) :=∀i∈Y,(oddShift n i).primeFactors⊆B
theorem retained {n : ℕ} {Y B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yo : Y⊆O n) (into : sends n Y B) : shifts n Y∣powers n B :=by
  let z:=shifts n Y
  have zp : 0<z :=prod_pos (fun i _ => shift_pos n i)
  have all : z∣cof n :=prod_dvd_prod_of_subset _ _ _ yo
  have vn:=(Nat.factorization_le_iff_dvd zp.ne' hn.2.ne').mpr (all.trans (CofactorPairModel.cof_dvd hn))
  have sub : z.primeFactors⊆B :=by
    intro p hp
    have pr:=Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,iy,hit⟩:=(pr.prime.dvd_finsetProd_iff (oddShift n)).mp (Nat.dvd_of_mem_primeFactors hp)
    exact into i iy (Nat.mem_primeFactors.mpr ⟨pr,hit,(shift_pos n i).ne'⟩)
  change z∣powers n B
  calc z = ∏p∈z.primeFactors,p^z.factorization p :=Nat.prod_primeFactors_pow_factorization zp.ne'
       _ ∣ ∏p∈z.primeFactors,X n p :=prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (vn p))
       _ ∣ powers n B :=prod_dvd_prod_of_subset _ _ _ sub
theorem split (n : ℕ) (Y : Finset ℕ) :
    2^bits n Y*shifts n Y=∏i∈Y,(1+X n i) :=by
  unfold bits shifts;rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
  exact prod_congr rfl (fun i _ => Nat.ordProj_mul_ordCompl_eq_self (1+X n i) 2)
theorem defect {n : ℕ} {Y : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yo : Y⊆O n) (closed : sends n Y Y) : ∃d,0<d ∧ d≤2^bits n Y ∧
    powers n Y=shifts n Y*d ∧ (∏i∈Y,(1+X n i))*d=2^bits n Y*powers n Y :=by
  obtain ⟨d,eq⟩:=retained hn yo closed
  have pp : 0<powers n Y :=prod_pos (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (yo hi))).pos _)
  have sp : 0<shifts n Y :=prod_pos (fun i _ => shift_pos n i)
  have dp : 0<d :=by by_contra! h;rw [eq,show d=0 by omega,Nat.mul_zero] at pp;omega
  have cap : powers n Y≤∏i∈Y,(1+X n i) :=prod_le_prod' (fun i _ => by omega)
  rw [←split,eq,Nat.mul_comm (shifts n Y)] at cap
  refine ⟨d,dp,Nat.le_of_mul_le_mul_right cap sp,eq,?_⟩
  rw [←split,eq];ring
theorem frontier {n : ℕ} {Y A : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yo : Y⊆O n) (ay : A⊆Y) (live : Y.Nonempty) (no : sends n Y (Y\A)) :
    powers n A<2^bits n Y :=by
  have all:=retained hn yo no
  have pos : 0<powers n (Y\A) :=prod_pos (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (yo (mem_sdiff.mp hi).1))).pos _)
  have lim:=Nat.le_of_dvd pos all
  have strict : powers n Y<∏i∈Y,(1+X n i) :=
    prod_lt_prod_of_nonempty (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (yo hi))).pos _) (fun i _ => by omega) live
  have join : powers n (Y\A)*powers n A=powers n Y :=prod_sdiff ay
  rw [←join,←split] at strict
  exact Nat.lt_of_mul_lt_mul_left (by calc
    powers n (Y\A)*powers n A < _ :=strict
    _≤powers n (Y\A)*2^bits n Y :=by rw [Nat.mul_comm (powers n (Y\A))];exact Nat.mul_le_mul_left _ lim)
private theorem ratio_mul (xs : List ℕ) (pos : ∀x∈xs,0<x) :
    ExpansionBound.ratio xs*(xs.prod:ℚ)=((xs.map (1+·)).prod:ℕ) :=by
  induction xs with
  | nil => simp [ExpansionBound.ratio]
  | cons x xs ih =>
    have xp : (x:ℚ)≠0 :=by exact_mod_cast (pos x (by simp)).ne'
    have prev:=ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one,ExpansionBound.ratio]
    calc (1+1/(x:ℚ))*ExpansionBound.ratio xs*((x:ℚ)*(xs.prod:ℚ))=
         ((1+1/(x:ℚ))*x)*(ExpansionBound.ratio xs*(xs.prod:ℚ)) :=by ring
         _=_ :=by rw [prev];field_simp;ring
theorem component_cap {n : ℕ} {Y : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yo : Y⊆O n) (closed : sends n Y Y) : ∃d,0<d ∧ d≤2^bits n Y ∧
    ∀p∈Y,X n p≤ExpansionBound.cap d Y.card :=by
  obtain ⟨d,dp,db,_,eq⟩:=defect hn yo closed
  let M:=Y.val.map (X n)
  let L:=M.sort (·≤·)
  have sort : (L : Multiset ℕ)=M :=Multiset.sort_eq ..
  have len : L.length=Y.card :=by simp [L,M]
  have member x : x∈L ↔ ∃i∈Y,X n i=x :=by
    change x∈M.sort (·≤·) ↔ _
    rw [Multiset.mem_sort];exact Multiset.mem_map
  have pos x (h : x∈L) : 0<x :=by
    obtain ⟨i,hi,rfl⟩:=(member x).mp h
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (yo hi))).pos _
  have pl : L.prod=powers n Y :=congrArg Multiset.prod sort
  have sl : (L.map (1+·)).prod=∏i∈Y,(1+X n i) :=by
    have h:=congrArg (fun s : Multiset ℕ => (s.map (1+·)).prod) sort
    change _=(Y.val.map (fun i => 1+X n i)).prod
    simpa only [M,Multiset.map_coe,Multiset.prod_coe,Multiset.map_map,Function.comp_def] using h
  have rat:=ratio_mul L pos
  rw [pl,sl] at rat
  have pp : 0<powers n Y :=prod_pos (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (yo hi))).pos _)
  have ppq : (0:ℚ)<powers n Y :=by exact_mod_cast pp
  have dq : (d:ℚ)≠0 :=by exact_mod_cast dp.ne'
  have eqQ : ((∏i∈Y,(1+X n i)):ℕ)* (d:ℚ)=(2^bits n Y:ℕ)*(powers n Y:ℚ) :=by exact_mod_cast eq
  have de : ExpansionBound.ratio L=((2^bits n Y:ℕ):ℚ)/d :=by
    apply (eq_div_iff dq).mpr
    apply mul_right_cancel₀ ppq.ne'
    calc _=(ExpansionBound.ratio L*(powers n Y:ℚ))*d :=by ring
         _=_ :=by rw [rat,eqQ]
  refine ⟨d,dp,db,fun p hp => ?_⟩
  rw [←len]
  exact ExpansionBound.component_bound dp pos (Multiset.pairwise_sort ..) de _ ((member _).mpr ⟨p,hp,rfl⟩)
#print axioms component_cap
#print axioms retained
#print axioms defect
#print axioms frontier
end UnitaryResearch.CofactorClosedCore
