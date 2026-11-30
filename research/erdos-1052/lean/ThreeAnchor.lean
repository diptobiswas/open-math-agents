import PowerCore
import PowerTable07
import SharedFour
/-! When three is the only possible shared prime, its exponent cannot be three or four. -/
namespace UnitaryResearch.ThreeAnchor
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel
set_option maxHeartbeats 2000000

theorem force {n p e r f : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : shared n⊆{3}) (pf : p∈n.primeFactors)
    (pe : n.factorization p=e) (pr : r.Prime) (n2 : r≠2) (n3 : r≠3)
    (d : r∣1+p^e) (v : (1+p^e).factorization r=f) : r∈n.primeFactors ∧ n.factorization r=f := by
  have eq : 1+X n p=1+p^e := by rw [X,pe]
  have out : r∉shared n := fun h => n3 (mem_singleton.mp (only h))
  have val := UnitaryClosure.local_fact hn pf pr n2 (eq ▸ d) out
  have dn := (pr.dvd_mul.mp ((eq ▸ d).trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  exact ⟨Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩,val.trans (eq ▸ v)⟩

theorem budget {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (C : Finset ℕ) (inc : C⊆n.primeFactors)
    (dv : 2^b∣∏ p∈C,(1+X n p)) : b≤1+n.factorization 2 := by
  have d := dv.trans (prod_dvd_prod_of_subset _ _ (fun p => 1+X n p) inc)
  rw [show (∏ p∈n.primeFactors,(1+X n p))=2*n from UnitaryResearch.unitary_product hn] at d
  have b := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp d
  simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    show (2:ℕ).factorization 2=1 by decide +kernel] using b

theorem e3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : shared n⊆{3}) (e3 : n.factorization 3=3) : False := by
  have m3 : 3∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  obtain ⟨m7,e7⟩ := force (r:=7) (f:=1) hn only m3 e3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let C : Finset ℕ := {3,7}
  have incl : C⊆n.primeFactors := by simpa only [C,insert_subset_iff,singleton_subset_iff] using And.intro m3 m7
  have lo := budget (b:=5) hn C incl (by norm_num [C,X,e3,e7])
  have high : 6≤n.factorization 2 := by
    by_contra! low
    have opts : n.factorization 2=4 ∨ n.factorization 2=5 := by omega
    rcases opts with ea|ea
    · obtain ⟨m17,e17⟩ := force (r:=17) (f:=1) hn only (two hn) ea (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      have big := budget (b:=6) hn (insert 17 C) (insert_subset m17 incl) (by norm_num [C,X,e3,e7,e17])
      omega
    · obtain ⟨m11,e11⟩ := force (r:=11) (f:=1) hn only (two hn) ea (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      have big := budget (b:=7) hn (insert 11 C) (insert_subset m11 incl) (by norm_num [C,X,e3,e7,e11])
      omega
  apply ThreePowerTree.r0 hn
  apply PowerCore.state (C:=C) hn high
  · intro p hp
    exact mem_erase.mpr ⟨fun eq => (by decide : 2∉({3,7} : Finset ℕ)) (eq ▸ hp),incl hp⟩
  · exact only.trans (by decide : ({3}:Finset ℕ)⊆{3,7})
  · decide
  · norm_num [C,X,e3,e7]

theorem e4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : shared n⊆{3}) (e3 : n.factorization 3=4) : False := by
  have m3 : 3∈n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
  obtain ⟨m41,e41⟩ := force (r:=41) (f:=1) hn only m3 e3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨m7,e7⟩ := force (r:=7) (f:=1) hn only m41 e41 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let C : Finset ℕ := {3,41,7}
  have incl : C⊆n.primeFactors := by simpa only [C,insert_subset_iff,singleton_subset_iff] using And.intro m3 (And.intro m41 m7)
  have lo := budget (b:=5) hn C incl (by norm_num [C,X,e3,e41,e7])
  have high : 6≤n.factorization 2 := by
    by_contra! low
    have opts : n.factorization 2=4 ∨ n.factorization 2=5 := by omega
    rcases opts with ea|ea
    · obtain ⟨m17,e17⟩ := force (r:=17) (f:=1) hn only (two hn) ea (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      have big := budget (b:=6) hn (insert 17 C) (insert_subset m17 incl) (by norm_num [C,X,e3,e41,e7,e17])
      omega
    · obtain ⟨m11,e11⟩ := force (r:=11) (f:=1) hn only (two hn) ea (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      have big := budget (b:=7) hn (insert 11 C) (insert_subset m11 incl) (by norm_num [C,X,e3,e41,e7,e11])
      omega
  apply ThreePowerTree.r0 hn
  apply PowerCore.state (C:=C) hn high
  · intro p hp
    exact mem_erase.mpr ⟨fun eq => (by decide : 2∉({3,41,7} : Finset ℕ)) (eq ▸ hp),incl hp⟩
  · exact only.trans (by decide : ({3}:Finset ℕ)⊆{3,41,7})
  · decide
  · norm_num [C,X,e3,e41,e7]


theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (only : shared n⊆{3}) (bound : n.factorization 3≤4) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  by_cases e : n.factorization 3≤2
  · apply SharedFour.classify_four.mp
    have empty : (shared n).erase 3=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      (ne_of_mem_erase hp) (mem_singleton.mp (only (mem_of_mem_erase hp))))
    exact ⟨hn,e,by rw [empty]; norm_num⟩
  · rcases (show n.factorization 3=3 ∨ n.factorization 3=4 by omega) with h|h
    · exact (e3 hn only h).elim
    · exact (e4 hn only h).elim

#print axioms e3
#print axioms e4
#print axioms classify
end UnitaryResearch.ThreeAnchor
