import OddPressure
import NumeratorSlots

/-! An exact multiplicity budget for Graham-chain terminals. The list of available
odd prime factors may include the same prime several times. -/
namespace UnitaryResearch.PowerSlots
open Finset UnitaryResearch.NumeratorSlots UnitaryResearch.SplitModel UnitaryResearch.ComponentModel UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch
open UnitaryResearch.ResidualForest UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti path_bound one_add_le_B B_step)
set_option maxHeartbeats 1000000

theorem block {n r u q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hu : u∈nodes n) (hq : q∈P n)
    (pr : r.Prime) (du : r∣u) (dq : r∣q+1) : u∣q+1 ∧ 2*u≤q+1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  have pf := mem_of_mem_erase (mem_sdiff.mp hp).1
  have ep := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors pf)).mp (pr.dvd_of_dvd_pow du)
  subst r
  exact (child hn hq pr (ne_of_mem_erase (mem_sdiff.mp hp).1) dq (mem_sdiff.mp hp).2).2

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
    (sub : P ⊆ nodes n) (dem : Demand P F) (fp : ∀ r∈F, Nat.Prime r)
    (t : ℕ) (four : 4 ≤ t) (lo : ∀ p∈P, t≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)) ≤ weight t ^ F.length * (((t:ℚ)+1)/(t-3)) := by
  classical
  let link (q c : ℕ) := c∈P ∧ c∣q+1 ∧ 2*c≤q+1
  let g (q : ℕ) := if hit : ∃ c,link q c then hit.choose else 0
  have base q (hq : q∈P) := (component (SplitModel.subset (sub hq))).2.2
  have zero : 0∉P := fun h => by have := base _ h; omega
  have gs q (mem : g q∈P) : link q (g q) := by
    by_cases hit : ∃ c,link q c
    · simpa [g,dif_pos hit] using hit.choose_spec
    · simp [g,hit,zero] at mem
  let L := P.filter (fun q => g q∉P)
  have ls : L⊆P := filter_subset _ _
  have chains : (∏ q∈P,(1+1/(q:ℚ)))≤∏ q∈L,weight q := by
    apply path_bound g SparseKernel.weight P.card P rfl
    · exact fun q hq => by have := base q hq; omega
    · intro q _ mem
      have := (gs q mem).2.2
      have := base _ mem
      omega
    · intro q hq r hr mem eq
      exact unique_parent (sub mem) (SplitModel.subset (sub hq)) (SplitModel.subset (sub hr)) (gs q mem).2.1 (eq ▸ (gs r (eq ▸ mem)).2.1)
    · exact fun q hq => one_add_le_B (by have := base q hq; omega)
    · exact fun q _ mem => B_step (by have := base _ mem; omega) (gs q mem).2.2

  let uses (q : ℕ) := ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣q+1
  let U := L.filter uses
  let V := L.filter (fun q => ¬uses q)
  let c (q : ℕ) := if h : uses q then h.choose else 0
  have data q (hq : q∈U) : (c q).Prime ∧ c q≠2 ∧ c q∣q+1 := by
    have ex := (mem_filter.mp hq).2
    simpa only [c,dif_pos ex] using ex.choose_spec
  have outside q (hq : q∈U) u (hu : u∈P) : ¬c q∣u := by
    intro du
    have l : link q u := ⟨hu,block hn (sub hu) (SplitModel.subset (sub (ls (mem_filter.mp hq).1)))
      (data q hq).1 du (data q hq).2.2⟩
    have ex : ∃ w,link q w := ⟨u,l⟩
    exact (mem_filter.mp (mem_filter.mp hq).1).2 (by simpa [g,dif_pos ex] using ex.choose_spec.1)
  let Z := ∏ q ∈ U, c q
  have cd : Z ∣ ∏ q ∈ P,(q+1) := (prod_dvd_prod_of_dvd _ _ (fun q h => (data q h).2.2)).trans
    (prod_dvd_prod_of_subset _ _ _ (Subset.trans (filter_subset _ _) ls))
  have rel : Z.Coprime (∏ q ∈ P,q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro u hu
    exact (data q hq).1.coprime_iff_not_dvd.mpr (outside q hq u hu)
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
end UnitaryResearch.PowerSlots
