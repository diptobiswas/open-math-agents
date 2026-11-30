import PowerTable06
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [5,3,7] [5,3,3] 6 (64/45:ℚ) (13/9:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 32 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [5,3,7] [5,3,3] 6 32 6,x∈([11,17,19,23,29,31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit | hit | hit
  · subst q
    apply r2 hn
    convert descend mem sub ex least dem low high [5,3] [11,5,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r104 hn
    convert descend mem sub ex least dem low high [5] [17,5] 9 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r112 hn
    convert descend mem sub ex least dem low high [3,3] [19,3,3] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r131 hn
    convert descend mem sub ex least dem low high [5,3] [23,5,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r136 hn
    convert descend mem sub ex least dem low high [3] [29,3] 15 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r137 hn
    convert descend mem sub ex least dem low high [5,3,3] [31,5,3,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r0 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [3,7] [3,3,3] 3 (32/27:ℚ) (65/54:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 21 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [3,7] [3,3,3] 3 21 5,x∈([5,11,17] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r1 hn
    convert descend mem sub ex least dem low high [3,3] [5,3,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r138 hn
    convert descend mem sub ex least dem low high [3,3] [11,3,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r141 hn
    convert descend mem sub ex least dem low high [3] [17,3] 9 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
