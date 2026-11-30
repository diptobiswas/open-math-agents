import PriceZ07
import PriceZ11
import PriceZ13
import PriceZ17
import PriceZ19
import PriceZ23
import PriceZ29
import PriceZ31
import PriceZ37
import PriceZ41
import PriceZ43
import PriceZ47
import ResidualA01
import ResidualA03
import ResidualA05
import ResidualA07
/-! Without any size cutoff, an odd binary exponent permits only three or five
as the unique odd prime receiving factors from multiple shifted prime powers. -/
namespace UnitaryResearch.OddSingleton
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.ResidueSmooth
open UnitaryResearch.UnrestrictedBinary UnitaryResearch.OddChainCases
set_option maxHeartbeats 1700000

theorem primes {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (only : shared n={z}) : z=3 ∨ z=5 := by
  have hz : z∈shared n := only ▸ mem_singleton_self z
  have zp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hz).1)
  have n2 := ne_of_mem_erase (mem_filter.mp hz).1
  by_cases hi : 9≤n.factorization 2
  · have six : n≠6 := by rintro rfl; norm_num [show Nat.factorization 6 2=1 by decide +kernel] at hi
    have mass := OddPressure.odd_bound hn od six
    rw [only,ResidueSmooth.mass,sum_singleton] at mass
    have bound : z<49 := by
      by_contra! large
      exact mass.not_ge (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<49) (by exact_mod_cast large))
    have choices : z=3 ∨ z=5 ∨ z=7 ∨ z=11 ∨ z=13 ∨ z=17 ∨ z=19 ∨ z=23 ∨ z=29 ∨ z=31 ∨ z=37 ∨ z=41 ∨ z=43 ∨ z=47 := by
      interval_cases z <;> first | contradiction | decide | norm_num at zp
    rcases choices with h|h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
    all_goals exfalso
    all_goals first | exact z7 hn od hi only | exact z11 hn od hi only | exact z13 hn od hi only |
      exact z17 hn od hi only | exact z19 hn od hi only | exact z23 hn od hi only | exact z29 hn od hi only |
      exact z31 hn od hi only | exact z37 hn od hi only | exact z41 hn od hi only | exact z43 hn od hi only | exact z47 hn od hi only
  · obtain ⟨j,hj⟩ := od
    have low : n.factorization 2=1 ∨ n.factorization 2=3 ∨ n.factorization 2=5 ∨ n.factorization 2=7 := by omega
    rcases low with a|a|a|a
    · rcases a1 hn a with h|h
      · subst n
        have none : shared 6=∅ := by decide +kernel
        rw [none] at hz
        simp at hz
      · subst n
        have eq : shared 90={3} := by decide +kernel
        rw [eq] at hz
        exact Or.inl (mem_singleton.mp hz)
    · exact (a3 hn a).elim
    · exact (a5 hn a).elim
    · exact (a7 hn a).elim
#print axioms primes
end UnitaryResearch.OddSingleton
