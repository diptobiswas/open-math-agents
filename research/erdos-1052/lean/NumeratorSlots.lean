import SparseTransitions

/-! An exact multiplicity budget for Graham-chain terminals. The list of available
odd prime factors may include the same prime several times. -/
namespace UnitaryResearch.NumeratorSlots
open Finset UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch
open UnitaryResearch.ResidualForest UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti)
set_option maxHeartbeats 1000000

def Demand (P : Finset ℕ) (F : List ℕ) : Prop :=
  ∃ b : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^b * F.prod * ∏ p ∈ P, p

private theorem count_list (F : List ℕ) (h : ∀ p∈F, Nat.Prime p) :
    F.prod.primeFactorsList.length = F.length := by
  induction F with
  | nil => simp
  | cons p F ih =>
    have pr := h p (by simp)
    have rest : ∀ q∈F, Nat.Prime q := fun q hq => h q (by simp [hq])
    have nz : F.prod≠0 := List.prod_ne_zero (fun hh => (rest 0 hh).ne_zero rfl)
    have per := (Nat.perm_primeFactorsList_mul pr.ne_zero nz).length_eq
    simpa [Nat.primeFactorsList_prime pr,ih rest] using per

private theorem count_set (U : Finset ℕ) (c : ℕ → ℕ) (pr : ∀ q∈U, Nat.Prime (c q)) :
    (∏ q ∈ U, c q).primeFactorsList.length = U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    have cp := pr x (mem_insert_self _ _)
    have rest : ∀ q∈U, Nat.Prime (c q) := fun q h => pr q (mem_insert_of_mem h)
    have nz := (Finset.prod_pos (fun q h => (rest q h).pos)).ne'
    have per := (Nat.perm_primeFactorsList_mul cp.ne_zero nz).length_eq
    simpa [hx,Nat.primeFactorsList_prime cp,ih rest] using per

theorem tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P : Finset ℕ) (F : List ℕ)
    (sub : P ⊆ simple n) (dem : Demand P F) (fp : ∀ r∈F, Nat.Prime r)
    (t : ℕ) (four : 4 ≤ t) (lo : ∀ p∈P, t≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)) ≤ weight t ^ F.length * (((t:ℚ)+1)/(t-3)) := by
  classical
  let K := n.primeFactors \ P
  have pf p (h : p∈P) := mem_of_mem_erase (mem_filter.mp (sub h)).1
  obtain ⟨L,ls,terminal,chains⟩ := pruned_forest hn P K sub (by
    intro p hp c hc out _
    by_contra bad
    exact out (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp hc).1,bad⟩))
  let uses (q : ℕ) := ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣q+1
  let U := L.filter uses
  let V := L.filter (fun q => ¬uses q)
  let c (q : ℕ) := if h : uses q then h.choose else 0
  have data q (hq : q∈U) : (c q).Prime ∧ c q≠2 ∧ c q∣q+1 := by
    have ex := (mem_filter.mp hq).2
    simpa only [c,dif_pos ex] using ex.choose_spec
  have outside q (hq : q∈U) : c q∉P := by
    obtain ⟨cp,ne,d⟩ := data q hq
    rcases mem_union.mp (terminal q (mem_filter.mp hq).1 (c q) cp ne d) with rep|k
    · intro inc
      have := (mem_filter.mp (sub inc)).2
      have := (mem_filter.mp rep).2.2
      omega
    · exact (mem_sdiff.mp k).2
  let Z := ∏ q ∈ U, c q
  have cd : Z ∣ ∏ q ∈ P,(q+1) := (prod_dvd_prod_of_dvd _ _ (fun q h => (data q h).2.2)).trans
    (prod_dvd_prod_of_subset _ _ _ (Subset.trans (filter_subset _ _) ls))
  have rel : Z.Coprime (∏ q ∈ P,q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro u hu
    exact (Nat.coprime_primes (data q hq).1 (Nat.prime_of_mem_primeFactors (pf u hu))).mpr
      (fun eq => outside q hq (eq ▸ hu))
  have odd : Z.Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun q hq =>
    (Nat.coprime_primes (data q hq).1 Nat.prime_two).mpr (data q hq).2.1)
  obtain ⟨b,db⟩ := dem
  have divides : Z ∣ F.prod := (odd.pow_right b).dvd_of_dvd_mul_left (rel.dvd_of_dvd_mul_right (cd.trans db))
  have nz : F.prod≠0 := List.prod_ne_zero (fun hh => (fp 0 hh).ne_zero rfl)
  have card := (Nat.primeFactorsList_sublist_of_dvd divides nz).length_le
  change (∏ q ∈ U,c q).primeFactorsList.length ≤ _ at card
  rw [count_set U c (fun q h => (data q h).1),count_list F fp] at card
  have tp : (4:ℚ) ≤ t := by exact_mod_cast four
  have pos q (h : q∈L) : 0 ≤ weight q := by
    have low : (t:ℚ)≤q := by exact_mod_cast lo q (ls h)
    exact div_nonneg (by linarith) (by linarith)
  have ru : ∏ q ∈ U,weight q ≤ weight t^F.length := by
    calc ∏ q ∈ U,weight q ≤ ∏ _q ∈ U,weight t :=
           prod_le_prod (fun q h => pos q (mem_filter.mp h).1)
             (fun q h => B_anti (by omega) (lo q (ls (mem_filter.mp h).1)))
         _ ≤ _ := by
           rw [prod_const]
           apply pow_le_pow_right₀ _ card
           apply (one_le_div (by linarith : (0:ℚ)<t-1)).mpr
           linarith
  have rv : ∏ q ∈ V,weight q ≤ ((t:ℚ)+1)/(t-3) := by
    apply binary_tail four
    intro q h
    obtain ⟨hq,no⟩ := mem_filter.mp h
    refine ⟨lo q (ls hq),(q+1).factorization 2,UnitaryResearch.SmoothMass.lone_two (by omega) ?_⟩
    intro c cp d
    by_contra ne
    exact no ⟨c,cp,ne,d⟩
  apply chains.trans
  change ∏ q ∈ L,weight q ≤ _
  rw [←prod_filter_mul_prod_filter_not L uses]
  exact mul_le_mul ru rv (prod_nonneg fun q h => pos q (mem_filter.mp h).1)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

#print axioms tail
end UnitaryResearch.NumeratorSlots
