import ComponentSmall
import ComponentTable16
import SmallKnown

/-! Classification when an odd prime cannot divide two distinct shifted components. -/
namespace UnitaryResearch.ComponentClassification
open Finset UnitaryResearch.ComponentModel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

private theorem from_gcd {n : ℕ}
    (h : ∀ p∈n.primeFactors,∀ u∈n.primeFactors,p≠u →
      ((1+X n p).gcd (1+X n u)).primeFactors ⊆ ({2}:Finset ℕ)) : Single n := by
  intro p hp u hu r pr ne d1 d2
  by_contra unequal
  have gd := Nat.dvd_gcd d1 d2
  have pos : 0<(1+X n p).gcd (1+X n u) := Nat.gcd_pos_of_pos_left _ (by omega)
  exact ne (Finset.mem_singleton.mp (h p hp u hu unequal (Nat.mem_primeFactors.mpr ⟨pr,gd,pos.ne'⟩)))

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Single n) : n=6 ∨ n=60 ∨ n=87360 := by
  let a := n.factorization 2
  by_cases high : 36≤a
  · exact (ComponentTable.r0 ⟨hn,hs,high⟩ (ComponentRules.start n)).elim
  have lo : 1≤a := fact_pos (two hn)
  have opts : a∈Finset.Icc 1 35 := mem_Icc.mpr ⟨lo,by omega⟩
  have options : a∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] : List ℕ) := List.mem_toFinset.mp ((by decide +kernel : Finset.Icc 1 35 ⊆ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] : List ℕ).toFinset) opts)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea | ea
  · exact Or.inl (ComponentSmall.a1 hn hs ea)
  · exact Or.inr (Or.inl (ComponentSmall.a2 hn hs ea))
  · exact (ComponentSmall.a3 hn hs ea).elim
  · exact (ComponentSmall.a4 hn hs ea).elim
  · exact (ComponentSmall.a5 hn hs ea).elim
  · exact Or.inr (Or.inr (ComponentSmall.a6 hn hs ea))
  · exact (ComponentSmall.a7 hn hs ea).elim
  · exact (ComponentSmall.a8 hn hs ea).elim
  · exact (ComponentSmall.a9 hn hs ea).elim
  · exact (ComponentSmall.a10 hn hs ea).elim
  · exact (ComponentSmall.a11 hn hs ea).elim
  · exact (ComponentSmall.a12 hn hs ea).elim
  · exact (ComponentSmall.a13 hn hs ea).elim
  · exact (ComponentSmall.a14 hn hs ea).elim
  · exact (ComponentSmall.a15 hn hs ea).elim
  · exact (ComponentSmall.a16 hn hs ea).elim
  · exact (ComponentSmall.a17 hn hs ea).elim
  · exact (ComponentSmall.a18 hn hs ea).elim
  · exact (ComponentSmall.a19 hn hs ea).elim
  · exact (ComponentSmall.a20 hn hs ea).elim
  · exact (ComponentSmall.a21 hn hs ea).elim
  · exact (ComponentSmall.a22 hn hs ea).elim
  · exact (ComponentSmall.a23 hn hs ea).elim
  · exact (ComponentSmall.a24 hn hs ea).elim
  · exact (ComponentSmall.a25 hn hs ea).elim
  · exact (ComponentSmall.a26 hn hs ea).elim
  · exact (ComponentSmall.a27 hn hs ea).elim
  · exact (ComponentSmall.a28 hn hs ea).elim
  · exact (ComponentSmall.a29 hn hs ea).elim
  · exact (ComponentSmall.a30 hn hs ea).elim
  · exact (ComponentSmall.a31 hn hs ea).elim
  · exact (ComponentSmall.a32 hn hs ea).elim
  · exact (ComponentSmall.a33 hn hs ea).elim
  · exact (ComponentSmall.a34 hn hs ea).elim
  · exact (ComponentSmall.a35 hn hs ea).elim

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ Single n) ↔ n=6 ∨ n=60 ∨ n=87360 := by
  constructor
  · rintro ⟨hn,hs⟩
    exact classify hn hs
  · intro h
    refine ⟨(SmallKnown.known_thin h).1,?_⟩
    rcases h with rfl|rfl|rfl <;> apply from_gcd <;> decide +kernel

theorem collision_of_new {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (s : n≠6) (t : n≠60) (u : n≠87360) :
    ∃ p∈n.primeFactors,∃ q∈n.primeFactors,∃ r : ℕ,
      r.Prime ∧ r≠2 ∧ r∣1+X n p ∧ r∣1+X n q ∧ p≠q := by
  by_contra! no
  exact (classify hn (fun p hp q hq r pr ne d e => no p hp q hq r pr ne d e)).elim s (fun h => h.elim t u)

#print axioms iff
#print axioms collision_of_new
end UnitaryResearch.ComponentClassification
