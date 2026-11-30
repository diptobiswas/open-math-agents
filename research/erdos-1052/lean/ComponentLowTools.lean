import ComponentModel
import SmallBinary

/-! Exact forced powers and incompatible suppliers for the finite binary exponents. -/
namespace UnitaryResearch.ComponentLowTools
open Finset UnitaryResearch.ComponentModel UnitaryResearch.PrimeForest
set_option maxHeartbeats 2000000

theorem force {n p e r f : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (single : Single n) (pf : p∈n.primeFactors)
    (pe : n.factorization p=e) (pr : r.Prime) (n2 : r≠2)
    (d : r∣1+p^e) (lo : r^f∣1+p^e) (hi : ¬r^(f+1)∣1+p^e) : r∈n.primeFactors ∧ n.factorization r=f := by
  apply fixed hn single pf pe pr n2 d
  have eq k := pr.pow_dvd_iff_le_factorization (n:=1+p^e) (by positivity) (k:=k)
  have a := (eq f).mp lo
  have b : ¬f+1≤(1+p^e).factorization r := fun h => hi ((eq (f+1)).mpr h)
  omega

theorem collision {n p e u g r : ℕ} (single : Single n) (pf : p∈n.primeFactors) (pe : n.factorization p=e)
    (uf : u∈n.primeFactors) (ue : n.factorization u=g) (pr : r.Prime) (n2 : r≠2) (ne : p≠u)
    (d : r∣1+p^e) (f : r∣1+u^g) : False :=
  ne (single p pf u uf r pr n2 (by simpa only [X,pe] using d) (by simpa only [X,ue] using f))

#print axioms force
#print axioms collision
end UnitaryResearch.ComponentLowTools
