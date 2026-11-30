import OMAStatements.S_mo_350003
import Mathlib

/-!
# Connected Hausdorff space with prescribed fibers

The finite-support subgroup of a product of circles realizes every nonzero
fiber cardinality up to its own size. A coordinatewise multiplication map is
surjective, so all its fibers have the cardinality of its kernel.

Source: https://mathoverflow.net/questions/350003
Proof: @diptobiswas
-/

noncomputable section
namespace UniformFibers
open Cardinal Set

abbrev C := AddCircle (1 : ℝ)
abbrev X := C →₀ C

abbrev coordTopology : TopologicalSpace X :=
  TopologicalSpace.induced (fun x : X => (x : C → C)) inferInstance

local instance : TopologicalSpace X := coordTopology

theorem inducing : Topology.IsInducing (fun x : X => (x : C → C)) := ⟨rfl⟩

theorem hausdorff : T2Space X :=
  (show Topology.IsEmbedding (fun x : X => (x : C → C)) from ⟨inducing, DFunLike.coe_injective⟩).t2Space

theorem coordinate_continuous (i : C) : Continuous (fun x : X => x i) :=
  (continuous_apply i).comp inducing.continuous

/-- Join a point to zero using paths only on its finite support. -/
theorem connects (x : X) : Joined (0 : X) x := by
  classical
  let P (i : C) := PathConnectedSpace.somePath (0 : C) (x i)
  let curve (t : unitInterval) : X := Finsupp.onFinset x.support
    (fun i => if i ∈ x.support then P i t else 0) (by intro i; split <;> simp_all)
  have hc : Continuous curve := by
    apply inducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun t => curve t i)
    by_cases h : i ∈ x.support
    · simpa only [curve, Finsupp.onFinset_apply, if_pos h] using (P i).continuous
    · simpa only [curve, Finsupp.onFinset_apply, if_neg h] using (continuous_const : Continuous (fun _ : unitInterval => (0 : C)))
  refine ⟨⟨⟨curve, hc⟩, ?_, ?_⟩⟩
  · ext i
    simp [curve]
  · ext i
    by_cases hi : i ∈ x.support
    · simp only [curve, Finsupp.onFinset_apply, if_pos hi, Path.target]
    · simp only [curve, Finsupp.onFinset_apply, if_neg hi, Finsupp.notMem_support_iff.mp hi]

theorem connected : ConnectedSpace X := by
  let : PathConnectedSpace X := ⟨inferInstance, fun x y => (connects x).symm.trans (connects y)⟩
  infer_instance

abbrev tor (n : ℕ) := (DistribSMul.toAddMonoidHom C n).ker

theorem infiniteCircle : Infinite C := by
  have h : (Ico (0 : ℝ) (0 + 1)).Infinite := Set.Ico_infinite (by norm_num)
  let : Infinite (Ico (0 : ℝ) (0+1)) := h.to_subtype
  exact Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective

theorem rootsExist {n : ℕ} (hn : 0 < n) (y : C) : ∃ x : C, n • x = y := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((r / n : ℝ) : C), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

/-- The n equally spaced points on the circle are exactly its n-torsion. -/
def torEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ tor n := by
  let f (i : Fin n) : tor n :=
    ⟨(((i.val : ℝ) / n * 1 : ℝ) : C), (AddCircle.nsmul_eq_zero_iff hn).mpr ⟨i, i.isLt, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply Fin.ext
    have he := congrArg (fun x : tor n => (x : C)) hij
    change (((i.val : ℝ) / n * 1 : ℝ) : C) = (((j.val : ℝ) / n * 1 : ℝ) : C) at he
    simp_rw [AddCircle.natCast_div_mul_eq_nsmul] at he
    apply nsmul_injOn_Iio_addOrderOf _ _ he <;> rw [AddCircle.addOrderOf_period_div hn]
    exacts [i.isLt, j.isLt]
  · intro y
    obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp (show n • (y : C) = 0 from y.property)
    exact ⟨⟨m, hm⟩, Subtype.ext he⟩

/-- Multiply each circle coordinate by its prescribed degree. -/
def scale (d : C → ℕ) : X →+ X where
  toFun x := Finsupp.onFinset x.support (fun i => d i • x i) (by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (fun h => hi (by simp [h])))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add]

@[simp] theorem scale_apply (d : C → ℕ) (x : X) (i : C) :
    scale d x i = d i • x i := rfl

theorem onto (d : C → ℕ) (hr : ∀ i (y : C), ∃ z : C, d i • z = y) :
    Function.Surjective (scale d) := by
  classical
  intro y
  let v (i : C) := if i ∈ y.support then (hr i (y i)).choose else 0
  let x : X := Finsupp.onFinset y.support v (by intro i; simp [v]; tauto)
  refine ⟨x, ?_⟩
  ext i
  by_cases hi : i ∈ y.support
  · simpa only [scale_apply, x, Finsupp.onFinset_apply, v, if_pos hi] using (hr i (y i)).choose_spec
  · simp only [scale_apply, x, Finsupp.onFinset_apply, v, if_neg hi, smul_zero,
      Finsupp.notMem_support_iff.mp hi]

open Classical in
def degree (s : Set C) (n : ℕ) (i : C) : ℕ := if i ∈ s then n else 1

theorem ker_inside {s : Set C} {n : ℕ} (x : (scale (degree s n)).ker) (i : s) :
    n • (x.val i) = 0 := by
  have h := DFunLike.congr_fun (show scale (degree s n) x.val = 0 from x.property) i.val
  simpa [degree, i.property] using h

theorem ker_outside {s : Set C} {n : ℕ} (x : (scale (degree s n)).ker) {i : C} (hi : i ∉ s) :
    x.val i = 0 := by
  have h := DFunLike.congr_fun (show scale (degree s n) x.val = 0 from x.property) i
  simpa [degree, hi] using h

def unpack {s : Set C} {n : ℕ} (x : (scale (degree s n)).ker) : s →₀ tor n := by
  classical
  exact Finsupp.onFinset (x.val.subtypeDomain (· ∈ s)).support
    (fun i => ⟨x.val i, ker_inside x i⟩) (by
      intro i hi
      apply Finsupp.mem_support_iff.mpr
      intro h
      apply hi
      exact Subtype.ext h)

def pack {s : Set C} {n : ℕ} (v : s →₀ tor n) : (scale (degree s n)).ker := by
  classical
  let x : X := (v.mapRange (fun z : tor n => (z : C)) rfl).extendDomain
  refine ⟨x, ?_⟩
  change scale (degree s n) x = 0
  ext i
  by_cases hi : i ∈ s
  · simpa [scale_apply, degree, x, hi] using
      (show n • ((v ⟨i,hi⟩ : tor n) : C) = 0 from (v ⟨i,hi⟩).property)
  · simp [scale_apply, degree, x, hi]

/-- Kernel elements are finitely supported torsion points on the selected coordinates. -/
def kerEquiv (s : Set C) (n : ℕ) : (scale (degree s n)).ker ≃ (s →₀ tor n) where
  toFun := unpack
  invFun := pack
  left_inv x := by
    classical
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ s
    · simp [pack, unpack, hi]
    · simp [pack, hi, ker_outside x hi]
  right_inv v := by
    classical
    ext i
    simp [unpack, pack]

theorem uniformMap (s : Set C) (n : ℕ) (hn : 0 < n) :
    ∃ f : X → X, Continuous f ∧ ∀ y : X,
      Cardinal.mk (f ⁻¹' {y}) = Cardinal.mk (s →₀ tor n) := by
  classical
  let d := degree s n
  let f := scale d
  have hs : Function.Surjective f := by
    apply onto
    intro i y
    apply rootsExist
    by_cases hi : i ∈ s <;> simp [d, degree, hi, hn]
  refine ⟨f, ?_, fun y => Cardinal.mk_congr
    ((AddMonoidHom.fiberEquivKerOfSurjective hs y).trans (kerEquiv s n))⟩
  apply inducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  exact (coordinate_continuous i).const_smul (d i)

/-- Use one coordinate for finite degrees and double an entire index set for infinite degrees. -/
theorem allCards : ∀ α : Cardinal, α ≠ 0 → α ≤ Cardinal.mk X →
    ∃ f : X → X, Continuous f ∧ ∀ y : X, Cardinal.mk (f ⁻¹' {y}) = α := by
  classical
  let : Infinite C := infiniteCircle
  intro α h0 hle
  by_cases hsmall : α < ℵ₀
  · have he := Cardinal.cast_toNat_of_lt_aleph0 hsmall
    have hn : 0 < α.toNat := by
      by_contra! hz
      have : α.toNat = 0 := Nat.eq_zero_of_le_zero hz
      simp [this] at he
      exact h0 he.symm
    obtain ⟨f, hc, hf⟩ := uniformMap {0} α.toNat hn
    refine ⟨f,hc,fun y => ?_⟩
    rw [hf, Cardinal.mk_finsupp_of_fintype, ← Cardinal.mk_congr (torEquiv hn)]
    simpa using he
  · have ha : ℵ₀ ≤ α := le_of_not_gt hsmall
    have hc : Cardinal.mk X = Cardinal.mk C := by simp [X]
    obtain ⟨e⟩ := (Cardinal.le_def α.out C).mp (by simpa [Cardinal.mk_out, hc] using hle)
    let s : Set C := Set.range e
    have hcard : Cardinal.mk s = α :=
      (Cardinal.mk_congr (Equiv.ofInjective e e.injective)).symm.trans (Cardinal.mk_out α)
    have : Infinite s := Cardinal.infinite_iff.mpr (hcard ▸ ha)
    let eq2 := torEquiv (show 0 < 2 by decide)
    have : Nontrivial (tor 2) := eq2.symm.nontrivial
    obtain ⟨f,hcont,hf⟩ := uniformMap s 2 (by decide)
    refine ⟨f,hcont,fun y => ?_⟩
    rw [hf, Cardinal.mk_finsupp_of_infinite, hcard, ← Cardinal.mk_congr eq2, Cardinal.mk_fin]
    exact max_eq_left ((Cardinal.natCast_le_aleph0 (n := 2)).trans ha)

end UniformFibers

open UniformFibers in
theorem OMA.solution : type_of% @OMA.S_mo_350003.main := by
  let : Infinite C := infiniteCircle
  exact ⟨X, coordTopology, connected, hausdorff, inferInstance, allCards⟩
