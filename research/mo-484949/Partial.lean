import Mathlib

open Set Filter Topology TopologicalSpace
open scoped Topology

/-!
# Compatible ultrametrics for rational-valued metric spaces

This file proves the separable case of MathOverflow 484949. In general,
clopen separation of disjoint closed sets suffices. The construction
uses a locally finite shrinking and labels each point by a member of its
finite clopen cover pattern. The remaining question is whether rational
distances guarantee that separation in nonseparable spaces.

See Alex J. Lemin and Vladimir Lemin, *On uniform rationalization of
ultrametrics*, and https://mathoverflow.net/questions/484949.
-/
namespace RationalDistance

universe u

abbrev Compatible (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ m : MetricSpace X, @IsUltrametricDist X m.toPseudoMetricSpace.toDist ∧
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t

theorem of_codes {X : Type u} [TopologicalSpace X] [T0Space X]
    {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (c : ℕ → X → E) (hc : ∀ n, Continuous (c n))
    (basis : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ n, ∀ y, c n y = c n x → y ∈ U) : Compatible X := by
  classical
  let f (x : X) : ℕ → E := fun n => c n x
  have cf : Continuous f := continuous_pi hc
  have hi : IsInducing f := isInducing_iff_nhds.mpr fun x => by
    refine le_antisymm (tendsto_iff_comap.mp cf.continuousAt) ?_
    intro s hs
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := basis x U hU hxU
    let V : Set (ℕ → E) := (fun z => z n) ⁻¹' {c n x}
    have vo : IsOpen V := (isOpen_discrete _).preimage (continuous_apply n)
    exact ⟨V, vo.mem_nhds (by rfl), fun y hy => hUs (hn y hy)⟩
  let : MetricSpace (ℕ → E) := PiNat.metricSpace
  let m := hi.isEmbedding.comapMetricSpace f
  refine ⟨m, @IsUltrametricDist.mk X m.toPseudoMetricSpace.toDist ?_, rfl⟩
  exact fun x y z => PiNat.dist_triangle_nonarch (f x) (f y) (f z)

def RationalDistances (X : Type u) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ q : ℚ, (q : ℝ) = dist x y

theorem clopen_basis {X : Type u} [MetricSpace X] (hr : RationalDistances X) :
    IsTopologicalBasis {s : Set X | IsClopen s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x U hx hU
  obtain ⟨r, hrpos, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨s, hs, hspos, hsr⟩ := exists_irrational_btwn hrpos
  have eq : Metric.ball x s = Metric.closedBall x s := by
    ext y
    obtain ⟨q, hq⟩ := hr y x
    change dist y x < s ↔ dist y x ≤ s
    exact ⟨le_of_lt, fun h => h.lt_of_ne (fun he => hs ⟨q, hq.trans he⟩)⟩
  exact ⟨Metric.ball x s, ⟨eq ▸ Metric.isClosed_closedBall, Metric.isOpen_ball⟩,
    Metric.mem_ball_self hspos, (Metric.ball_subset_ball hsr.le).trans hsub⟩

theorem second_countable {X : Type u} [MetricSpace X] [SecondCountableTopology X]
    (hr : RationalDistances X) : Compatible X := by
  classical
  obtain ⟨b, hbc, hbCount, hb⟩ := (clopen_basis hr).exists_countable
  let B := insert Set.univ b
  have hB : B.Countable := hbCount.insert _
  obtain ⟨e, he⟩ := hB.exists_eq_range (insert_nonempty _ _)
  have ecl (n : ℕ) : IsClopen (e n) := by
    have hn : e n ∈ B := he ▸ mem_range_self n
    rcases hn with hn | hn
    · rw [hn]; exact isClopen_univ
    · exact hbc hn
  let c (n : ℕ) (x : X) : Bool := decide (x ∈ e n)
  apply of_codes c
  · intro n
    apply (continuous_bool_rng true).mpr
    have eq : (c n ⁻¹' {true}) = e n := by ext y; simp [c]
    rw [eq]
    exact ecl n
  · intro x U hU hx
    obtain ⟨V, hV, hxV, hVU⟩ := hb.exists_subset_of_mem_open hx hU
    have hv : V ∈ B := mem_insert_of_mem _ hV
    obtain ⟨n, rfl⟩ := he ▸ hv
    exact ⟨n, fun y hy => hVU (by simpa [c, hxV] using hy)⟩


/-- The separation property called ultranormality. -/
def Separates (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ C : Set X, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

/-- An ultranormal metric space admits arbitrarily fine partitions into clopen fibers. -/
theorem small_partitions {X : Type u} [MetricSpace X] (separates : Separates X) :
    ∀ ε : ℝ, 0 < ε → ∃ c : X → WithDiscreteTopology X,
      Continuous c ∧ ∀ x y, c y = c x → dist y x < ε := by
  classical
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨v, vopen, vcovers, vfinite, vsmall⟩ :=
    precise_refinement (fun x : X => Metric.ball x (ε / 2)) (fun _ => Metric.isOpen_ball)
      (iUnion_eq_univ_iff.mpr fun x => ⟨x, Metric.mem_ball_self hhalf⟩)
  obtain ⟨a, acovers, aclosed, av⟩ :=
    exists_iUnion_eq_closed_subset vopen vfinite.point_finite vcovers
  have get (i : X) : ∃ C : Set X, IsClopen C ∧ a i ⊆ C ∧ C ⊆ v i := by
    obtain ⟨C, hC, ha, hv⟩ := separates (a i) (v i)ᶜ (aclosed i) (vopen i).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (av i))
    exact ⟨C, hC, ha, Set.disjoint_compl_right_iff_subset.mp hv⟩
  choose C hC ha hv using get
  have lf : LocallyFinite C := vfinite.subset hv
  let S (x : X) : Set X := {i | x ∈ C i}
  have nonempty (x : X) : (S x).Nonempty := by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp acovers x
    exact ⟨i, ha i hi⟩
  let label (x : X) : WithDiscreteTopology X := WithTopology.toTopology _ (nonempty x).choose
  refine ⟨label, ?_, ?_⟩
  · apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have keep : ∀ᶠ y in 𝓝 x, ∀ i ∈ S x, y ∈ C i :=
      (lf.point_finite x).eventually_all.mpr (fun i hi => (hC i).isOpen.mem_nhds hi)
    filter_upwards [keep, lf.eventually_subset (fun i => (hC i).isClosed) x] with y hy hy'
    have he : S y = S x := Subset.antisymm hy' (fun i hi => hy i hi)
    apply congrArg (WithTopology.toTopology _)
    exact (congrArg (fun s : {t : Set X // t.Nonempty} => s.property.choose)
      (show (⟨S y, nonempty y⟩ : {t : Set X // t.Nonempty}) = ⟨S x, nonempty x⟩ from Subtype.ext he))
  · intro x y h
    let i := (nonempty x).choose
    have ix : x ∈ C i := (nonempty x).choose_spec
    have ieq : (nonempty y).choose = i := congrArg WithTopology.ofTopology h
    have iy : y ∈ C i := ieq ▸ (nonempty y).choose_spec
    have hy := vsmall i (hv i iy)
    have hx := vsmall i (hv i ix)
    change dist y i < ε / 2 at hy
    change dist x i < ε / 2 at hx
    linarith [dist_triangle_right y x i]

theorem compatible_of_separates {X : Type u} [MetricSpace X] (hs : Separates X) :
    Compatible X := by
  have level (n : ℕ) := small_partitions hs (1 / (n + 1 : ℝ)) (by positivity)
  choose c hc hd using level
  apply of_codes c hc
  intro x U hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, fun y hy => hball ((hd n x y hy).trans hn)⟩

end RationalDistance

#print axioms RationalDistance.second_countable
#print axioms RationalDistance.compatible_of_separates
