import FullSolution

namespace DerivedRamanujan
open Nat Filter OMA.S_oeis_a192821 OMA.R_oeis_a192821_R1
open scoped Classical

lemma raw_window {S : ℕ → Prop} {d : ℝ} (dyadic : H2)
    (density : Tendsto (fun x : ℕ => (pref S x : ℝ)/primeCounting x) atTop (nhds d)) :
    Tendsto (fun x : ℕ => (cnt S x : ℝ)/primeCounting x) atTop (nhds (d/2)) := by
  have half : Tendsto (fun x : ℕ => x/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun n => ⟨2*n,fun x hx => by omega⟩
  have limits := density.sub ((density.comp half).mul dyadic)
  rw [show d-d*(1/2)=d/2 by ring] at limits
  apply limits.congr'
  filter_upwards [(Nat.tendsto_primeCounting.comp half).eventually_ge_atTop 1] with x hx
  have hreal : (pref S (x/2) : ℝ) + cnt S x = pref S x := by exact_mod_cast count_split S x
  have hp : (0:ℝ)<primeCounting (x/2) := by exact_mod_cast hx
  have hn : (0:ℝ)<primeCounting x := by
    exact_mod_cast lt_of_lt_of_le hx (monotone_primeCounting (Nat.div_le_self _ _))
  dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp
  linarith

def primesAtLevel : ℕ → ℕ → Prop
  | 0 => Nat.Prime
  | j+1 => IsValue (thr (primesAtLevel j))

theorem density_all (j : ℕ) :
    Tendsto (fun x : ℕ => (pref (primesAtLevel j) x : ℝ)/primeCounting x)
      atTop (nhds ((1/2:ℝ)^j)) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [Nat.tendsto_primeCounting.eventually_ge_atTop 1] with x hx
    have h : (primeCounting x : ℝ)≠0 := by exact_mod_cast (show primeCounting x≠0 by omega)
    simp [primesAtLevel,pref_prime,h]
  | succ j ih =>
    rw [pow_succ]
    simpa only [div_eq_mul_inv,one_mul,primesAtLevel] using
      one_level (by positivity : 0<(1/2:ℝ)^j) (dyadic_of_pnt pi_alt') ih

theorem index_all (j : ℕ) :
    Tendsto (fun n : ℕ => (primeCounting (thr (primesAtLevel j) n) : ℝ)/n)
      atTop (nhds ((2:ℝ)^(j+1))) := by
  have w := raw_window (dyadic_of_pnt pi_alt') (density_all j)
  have h := prime_index_limit (by positivity : (0:ℝ)<(1/2)^j/2) w
  convert h using 2
  simp [div_eq_mul_inv,pow_succ,mul_comm]

theorem eventual_bound (j B : ℕ) (hB : 2^(j+1)<B) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∃ m : ℕ, IsLeast (Thresholds (primesAtLevel j) n) m ∧ primeCounting m<B*n := by
  have w := raw_window (dyadic_of_pnt pi_alt') (density_all j)
  have hu := unbounded_window (by positivity : (0:ℝ)<(1/2)^j/2) w
  have ev := (tendsto_order.mp (index_all j)).2 (B:ℝ) (by exact_mod_cast hB)
  obtain ⟨N,nN⟩ := eventually_atTop.mp ev
  refine ⟨N+1,?_⟩
  intro n hn
  have h := nN n (by omega)
  have n0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hi := (div_lt_iff₀ n0).mp h
  exact ⟨_,⟨Nat.sInf_mem (thresholds_nonempty hu n),fun _ hm => Nat.sInf_le hm⟩,by exact_mod_cast hi⟩

end DerivedRamanujan
