import SharedTable16
import SharedSmall
import ComponentClassification

/-! A uniform lower bound on the reciprocal sum over all shared odd prime bases. -/
namespace UnitaryResearch.SharedClassification
open Finset UnitaryResearch.ComponentModel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : SharedProjection.Thin n) : n=6 ∨ n=60 ∨ n=87360 := by
  let a := n.factorization 2
  by_cases high : 36≤a
  · exact (SharedTable.r0 ⟨hn,hs,high⟩ (SharedRules.start n)).elim
  have lo : 1≤a := fact_pos (two hn)
  have opts : a∈Finset.Icc 1 35 := mem_Icc.mpr ⟨lo,by omega⟩
  have options : a∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] : List ℕ) := List.mem_toFinset.mp ((by decide +kernel : Finset.Icc 1 35 ⊆ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] : List ℕ).toFinset) opts)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea
  · exact Or.inl (SharedSmall.a1 hn hs ea)
  · exact Or.inr (Or.inl (SharedSmall.a2 hn hs ea))
  · exact (SharedSmall.a3 hn hs ea).elim
  · exact (SharedSmall.a4 hn hs ea).elim
  · exact (SharedSmall.a5 hn hs ea).elim
  · exact Or.inr (Or.inr (SharedSmall.a6 hn hs ea))
  · exact (SharedSmall.a7 hn hs ea).elim
  · exact (SharedSmall.a8 hn hs ea).elim
  · exact (SharedSmall.a9 hn hs ea).elim
  · exact (SharedSmall.a10 hn hs ea).elim
  · exact (SharedSmall.a11 hn hs ea).elim
  · exact (SharedSmall.a12 hn hs ea).elim
  · exact (SharedSmall.a13 hn hs ea).elim
  · exact (SharedSmall.a14 hn hs ea).elim
  · exact (SharedSmall.a15 hn hs ea).elim
  · exact (SharedSmall.a16 hn hs ea).elim
  · exact (SharedSmall.a17 hn hs ea).elim
  · exact (SharedSmall.a18 hn hs ea).elim
  · exact (SharedSmall.a19 hn hs ea).elim
  · exact (SharedSmall.a20 hn hs ea).elim
  · exact (SharedSmall.a21 hn hs ea).elim
  · exact (SharedSmall.a22 hn hs ea).elim
  · exact (SharedSmall.a23 hn hs ea).elim
  · exact (SharedSmall.a24 hn hs ea).elim
  · exact (SharedSmall.a25 hn hs ea).elim
  · exact (SharedSmall.a26 hn hs ea).elim
  · exact (SharedSmall.a27 hn hs ea).elim
  · exact (SharedSmall.a28 hn hs ea).elim
  · exact (SharedSmall.a29 hn hs ea).elim
  · exact (SharedSmall.a30 hn hs ea).elim
  · exact (SharedSmall.a31 hn hs ea).elim
  · exact (SharedSmall.a32 hn hs ea).elim
  · exact (SharedSmall.a33 hn hs ea).elim
  · exact (SharedSmall.a34 hn hs ea).elim
  · exact (SharedSmall.a35 hn hs ea).elim

theorem pressure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (s : n≠6) (t : n≠60) (u : n≠87360) :
    (1:ℚ)/10^12 < ∑ p∈SplitModel.shared n,(1:ℚ)/p := by
  by_contra! small
  have e : (1:ℚ)/10^12=SharedProjection.eps := by norm_num [SharedProjection.eps,SharedProjection.K]
  rw [e] at small
  have bound : SharedProjection.Thin n := small
  exact (classify hn bound).elim s (fun h => h.elim t u)

#print axioms classify
#print axioms pressure
end UnitaryResearch.SharedClassification
