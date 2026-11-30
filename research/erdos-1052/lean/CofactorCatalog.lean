import CofactorCapacity
/-! Interface between local shift divisibility, a finite support and
the capacity estimate. Numeric certificates only need small individual shifts. -/
namespace UnitaryResearch.CofactorCatalog
open Nat Finset ArithmeticFunction UnitaryResearch.CofactorBalance UnitaryResearch.ComponentModel
open UnitaryResearch.CofactorCapacity
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 2100000
theorem shift_zero (p : ℕ) : shifted p 0=1 := by unfold shifted;rw [pow_zero];decide +kernel
theorem localCap {n p P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pn : p≠2)
    (Pg : 3≤P) (small : ∀ q∈(cof n).primeFactors,q≤P) :
    n.factorization p≤(P-1)/2 ∧ shifted p (n.factorization p)∣CofactorSmooth.budget P := by
  by_cases eq : n.factorization p=0
  · rw [eq,shift_zero];exact ⟨Nat.zero_le _,one_dvd _⟩
  · have base : p∈O n := mem_erase.mpr ⟨pn,show p∈n.factorization.support from Finsupp.mem_support_iff.mpr eq⟩
    have c:=CofactorSmooth.cap base Pg small
    exact ⟨by omega,(dvd_prod_of_mem (oddShift n) base).trans (CofactorSmooth.cofactor_dvd hn Pg small)⟩
theorem counts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (prime : ∀ p∈T,p.Prime ∧ p≠2) (three : 3∈T) (cover : (cof n).primeFactors⊆T) :
    let v:ℕ→ℕ:=fun p => n.factorization p
    used T v∣mass T v ∧ n.primeFactors.card+(∑ p∈T,Ω (shifted p (v p)))≤1+(∑ p∈T,if v p=0 then 0 else 1)+(∑ p∈T,v p) := by
  let v:ℕ→ℕ:=fun p => n.factorization p
  obtain ⟨d,low⟩:=capacity hn T prime three cover
  have u : Ω (used T v)=∑ p∈T,Ω (shifted p (v p)) := prod_omega (fun p _ => shift_pos n p)
  have m : Ω (mass T v)=∑ p∈T,v p := by
    change Ω (∏ p∈T,p^v p)=_
    rw [prod_omega (fun p h => pow_pos (prime p h).1.pos _)]
    exact sum_congr rfl (fun p h => cardFactors_apply_prime_pow (prime p h).1)
  have a : (active T v).card=∑ p∈T,if v p=0 then 0 else 1 := by
    rw [active,card_filter]
    apply sum_congr rfl
    intro p _
    split <;> simp_all
  exact ⟨d,(by change n.primeFactors.card+Ω (used T v)≤1+(active T v).card+Ω (mass T v) at low; rwa [u,m,a] at low)⟩
#print axioms counts
end UnitaryResearch.CofactorCatalog
