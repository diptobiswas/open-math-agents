import SharedProjection
import ConflictPairs
import SmallBinary

/-! Exact forced powers and incompatible suppliers for the finite binary exponents. -/
namespace UnitaryResearch.SharedSmallTools
open Finset UnitaryResearch.SharedProjection UnitaryResearch.SplitModel UnitaryResearch.ComponentModel UnitaryResearch.PrimeForest
set_option maxHeartbeats 2000000

theorem force {n p e r f : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : Thin n) (pf : p∈n.primeFactors)
    (pe : n.factorization p=e) (pr : r.Prime) (n2 : r≠2)
    (d : r∣1+p^e) (lo : r^f∣1+p^e) (hi : ¬r^(f+1)∣1+p^e) (lt : r<K) : r∈n.primeFactors ∧ n.factorization r=f := by
  have eqp : 1+X n p=1+p^e := by rw [X,pe]
  have out : r∉shared n := fun h => lt.not_ge (SharedProjection.floor small h)
  have val := UnitaryClosure.local_fact hn pf pr n2 (eqp ▸ d) out
  have dn := (pr.dvd_mul.mp ((eqp ▸ d).trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  refine ⟨Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩,?_⟩
  rw [val,eqp]
  have eq k := pr.pow_dvd_iff_le_factorization (n:=1+p^e) (by positivity) (k:=k)
  have a := (eq f).mp lo
  have b : ¬f+1≤(1+p^e).factorization r := fun h => hi ((eq (f+1)).mpr h)
  omega

theorem collision {n p e u g r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : Thin n) (pf : p∈n.primeFactors) (pe : n.factorization p=e)
    (uf : u∈n.primeFactors) (ue : n.factorization u=g) (pr : r.Prime) (n2 : r≠2) (ne : p≠u)
    (d : r∣1+p^e) (f : r∣1+u^g) (lt : r<K) : False :=
  lt.not_ge (SharedProjection.floor small (ConflictPairs.shared_of_pair hn pf uf ne pr n2
    (by simpa only [X,pe] using d) (by simpa only [X,ue] using f)))

#print axioms force
#print axioms collision
end UnitaryResearch.SharedSmallTools
