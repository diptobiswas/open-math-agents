import CutBalance
import SparseTransitions

/-! When each odd prime is supplied by one numerator, its entire exact
prime power can be treated as one node of the divisibility forest. -/
namespace UnitaryResearch.ComponentModel
open Finset UnitaryResearch.PrimeForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 2000000

def X (n p : ℕ) := p^n.factorization p
def O (n : ℕ) := n.primeFactors.erase 2
def P (n : ℕ) := (O n).image (X n)
def Single (n : ℕ) := ∀ p∈n.primeFactors,∀ u∈n.primeFactors,∀ r : ℕ,
    r.Prime → r≠2 → r∣1+X n p → r∣1+X n u → p=u

theorem two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
  ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩

theorem value_min {n p : ℕ} (pf : p∈n.primeFactors) : (X n p).minFac=p :=
  (Nat.prime_of_mem_primeFactors pf).pow_minFac (by have := fact_pos pf; omega)

theorem fact_source {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : Single n) (pf : p∈n.primeFactors)
    (pr : r.Prime) (n2 : r≠2) (d : r∣1+X n p) :
    r∈n.primeFactors ∧ n.factorization r=(1+X n p).factorization r := by
  have hit := (pr.dvd_mul.mp (d.trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  refine ⟨Nat.mem_primeFactors.mpr ⟨pr,hit,hn.2.ne'⟩,?_⟩
  have eq := congrArg (fun v : ℕ => v.factorization r) (UnitaryResearch.unitary_product hn)
  change (∏ u∈n.primeFactors,(1+X n u)).factorization r=(2*n).factorization r at eq
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)),zero_add] at eq
  rw [←eq]
  exact sum_eq_single_of_mem p pf (fun u hu ne => Nat.factorization_eq_zero_of_not_dvd
    (fun du => ne (single u hu p pf r pr n2 du d)))

theorem fixed {n p e r f : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : Single n) (pf : p∈n.primeFactors)
    (pe : n.factorization p=e) (pr : r.Prime) (n2 : r≠2) (d : r∣1+p^e)
    (val : (1+p^e).factorization r=f) : r∈n.primeFactors ∧ n.factorization r=f := by
  have eq : X n p=p^e := by rw [X,pe]
  have h := fact_source hn single pf pr n2 (eq ▸ d)
  rwa [eq,val] at h

theorem inject {n : ℕ} : Set.InjOn (X n) (O n : Set ℕ) := by
  intro p hp q hq eq
  simpa only [value_min (mem_of_mem_erase hp),value_min (mem_of_mem_erase hq)] using congrArg Nat.minFac eq

theorem component {n q : ℕ} (hq : q∈P n) : Odd q ∧ IsPrimePow q ∧ 3≤q := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have ep := fact_pos (mem_of_mem_erase hp)
  have op := pr.odd_of_ne_two (ne_of_mem_erase hp)
  have le := Nat.le_self_pow (by omega : n.factorization p≠0) p
  exact ⟨op.pow,⟨p,_,pr.prime,ep,rfl⟩,by change 3≤p^_; have := pr.two_le; have := ne_of_mem_erase hp; omega⟩

theorem coprime {n q u : ℕ} (hq : q∈P n) (hu : u∈P n) (ne : q≠u) : q.Coprime u := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr))).mpr (fun eq => ne (congrArg (X n) eq))).pow_left _ |>.pow_right _

theorem unique {n c q u : ℕ} (single : Single n) (hc : c∈P n) (hq : q∈P n) (hu : u∈P n)
    (d : c∣q+1) (e : c∣u+1) : q=u := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  have dv : r∣X n r := dvd_pow_self r (by have := fact_pos (mem_of_mem_erase hr); omega)
  exact congrArg (X n) (single _ (mem_of_mem_erase hp) _ (mem_of_mem_erase hs) _
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)) (ne_of_mem_erase hr)
    (by rw [add_comm]; exact dv.trans d) (by rw [add_comm]; exact dv.trans e))

theorem parts {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : Single n) (hq : q∈P n) :
    ∃ C⊆P n,∃ v : ℕ,0<v ∧ q+1=2^v*(∏ c∈C,c) ∧ ∀ c∈C,c∣q+1 ∧ 2*c≤q+1 := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp hq
  let y := q+1
  let R := y.primeFactors.erase 2
  have oy := (component hq).1
  have ev : 2∣y := by dsimp [y]; obtain ⟨k,hk⟩ := oy; omega
  have y0 : y≠0 := by dsimp [y]; omega
  have pf2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,y0⟩
  have data r (hr : r∈R) : r∈O n ∧ X n r=r^y.factorization r := by
    have pf := mem_of_mem_erase hr
    have side : 1+X n p=y := by dsimp [y]; omega
    obtain ⟨mem,val⟩ := fact_source hn single (mem_of_mem_erase hp) (Nat.prime_of_mem_primeFactors pf) (ne_of_mem_erase hr)
      (side ▸ Nat.dvd_of_mem_primeFactors pf)
    exact ⟨mem_erase.mpr ⟨ne_of_mem_erase hr,mem⟩,by rw [X,val,side]⟩
  have sub : R⊆O n := fun r hr => (data r hr).1
  let C := R.image (X n)
  have cn : C⊆P n := image_subset_image sub
  have block : (∏ c∈C,c)=∏ r∈R,r^y.factorization r := by
    rw [show C=R.image (X n) from rfl,prod_image (inject.mono sub)]
    exact prod_congr rfl (fun r hr => (data r hr).2)
  have all := (Nat.prod_primeFactors_pow_factorization y0)
  rw [←mul_prod_erase _ _ pf2] at all
  refine ⟨C,cn,y.factorization 2,Nat.prime_two.factorization_pos_of_dvd y0 ev,by rw [block]; exact all,?_⟩
  intro c hc
  have dC : (∏ c∈C,c)∣y := by
    rw [block]
    exact ⟨2^y.factorization 2,all.trans (mul_comm _ _)⟩
  have dv : c∣y := (dvd_prod_of_mem id hc).trans dC
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr (component (cn hc)).1.not_two_dvd_nat
  exact ⟨dv,Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd ev dv)⟩

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1+1/(2:ℚ)^n.factorization 2)*SparseState.abund (P n)=2 := by
  have eq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  unfold SparseState.abund P
  rw [prod_image inject]
  simpa only [O,X,Nat.cast_pow] using eq

#print axioms fact_source
#print axioms parts
#print axioms balance
end UnitaryResearch.ComponentModel
