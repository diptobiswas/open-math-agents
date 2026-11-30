import CoprimeChainInsertions
import ComponentModel
import Equivalence
/-! Unitary perfect numbers with a bounded number of chain pieces
form a finite set, including a single chain with boundedly many omissions. -/
namespace UnitaryResearch.CofactorChainFiniteness
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CoprimeChainCover
open UnitaryResearch.CoprimeChainSearch
set_option maxHeartbeats 1600000
def allPowers (n : ℕ) :=n.primeFactors.image (X n)
def ordered (n : ℕ) :=(allPowers n).sort (·≤·)
def Covered (n k : ℕ) :=∃B : List (List ℕ),B.length≤k ∧ B.flatten=ordered n ∧ ∀L∈B,L.IsChain link
def OffChain (n k : ℕ) :=∃A : List ℕ,A.IsChain link ∧ A.Sublist (ordered n) ∧ (ordered n).length≤A.length+k
theorem pmem {n z : ℕ} (hz : z∈ordered n) : ∃p∈n.primeFactors,X n p=z :=
  mem_image.mp ((mem_sort _).mp hz)
theorem exacts (n : ℕ) (f : ℕ→ℕ) : ((ordered n).map f).prod=∏p∈n.primeFactors,f (X n p) :=by
  have inj : Set.InjOn (X n) (n.primeFactors:Set ℕ) :=by
    intro p pm q qm eq
    have pp:=Nat.prime_of_mem_primeFactors pm
    have qp:=Nat.prime_of_mem_primeFactors qm
    have d : p∣X n p :=dvd_pow_self _ (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pm;omega : n.factorization p≠0)
    exact (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow (eq ▸ d))
  calc _=∏z∈allPowers n,f z :=by
         change _=((allPowers n).val.map f).prod
         rw [←(allPowers n).sort_eq (·≤·)];rfl
       _=_ :=prod_image inj
theorem represented {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cov : Covered n k) :
    Represented 2 1 k n :=by
  obtain ⟨B,ct,eq,ch⟩:=cov
  refine ⟨B,ct,ch,?_,?_,?_,?_,?_⟩
  · rw [eq];intro z hz;obtain ⟨p,pm,rfl⟩:=pmem hz
    exact (Nat.prime_of_mem_primeFactors pm).two_le.trans (Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pm;omega : n.factorization p≠0) p)
  · rw [eq];exact pairwise_sort ..
  · rw [eq];apply (sort_nodup ..).pairwise_of_forall_ne
    intro x hx y hy ne
    obtain ⟨p,pm,rfl⟩:=pmem hx
    obtain ⟨q,qm,rfl⟩:=pmem hy
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)).mpr (fun e => ne (e ▸ rfl))).pow _ _
  all_goals
    have prod : (ordered n).prod=n :=by
      have m (L : List ℕ) : L.map (fun x => x)=L :=by induction L <;> simp_all
      simpa only [m] using (exacts n (fun x => x)).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    rw [eq,prod]
  · rw [one_mul,raised,exacts];exact (UnitaryResearch.unitary_product hn).symm
theorem finite (k : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Covered n k}.Finite :=
  (CoprimeChainCover.finite (N:=2) (D:=1) (by decide) k).subset (fun _ h => represented h.1 h.2)
theorem omissions (k : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ OffChain n k}.Finite :=by
  apply (finite (2*k+1)).subset
  rintro n ⟨hn,A,ch,sub,size⟩;exact ⟨hn,CoprimeChainInsertions.cover ch sub k size⟩
theorem assigned_iff :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 ↔ ∃k,∀n,Erdos1052.IsUnitaryPerfect n → OffChain n k :=by
  rw [Equivalence.assigned_iff_finite]
  constructor
  · intro finiteAll
    obtain ⟨F,hF⟩:=finiteAll.exists_finset
    refine ⟨F.sup (fun n => (ordered n).length),?_⟩
    intro n hn
    exact ⟨[],by simp,List.nil_sublist _,by simpa using Finset.le_sup (f:=fun n => (ordered n).length) ((hF n).mpr hn)⟩
  · rintro ⟨k,h⟩
    exact (omissions k).subset (fun n hn => ⟨hn,h n hn⟩)
#print axioms assigned_iff
#print axioms finite
#print axioms omissions
end UnitaryResearch.CofactorChainFiniteness
