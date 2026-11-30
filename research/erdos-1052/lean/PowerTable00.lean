import PowerSlotRules
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r141 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [17,3,7] [17,3] 18 (64/51:ℚ) (65/51:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 19 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [17,3,7] [17,3] 18 19 5,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r140 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [23,11,3,7] [23,11,3] 24 (1024/759:ℚ) (1040/759:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 27 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [23,11,3,7] [23,11,3] 24 27 5,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r139 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [17,11,3,7] [17,11] 18 (256/187:ℚ) (260/187:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 23 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [17,11,3,7] [17,11] 18 23 5,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r138 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [11,3,7] [11,3,3] 12 (128/99:ℚ) (130/99:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 25 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [11,3,7] [11,3,3] 12 25 5,x∈([17,23] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r139 hn
    convert descend mem sub ex least dem low high [11] [17,11] 9 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r140 hn
    convert descend mem sub ex least dem low high [11,3] [23,11,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r137 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,5,3,7] [31,5,3,3] 32 (2048/1395:ℚ) (416/279:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 42 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,5,3,7] [31,5,3,3] 32 42 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r136 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [29,5,3,7] [29,3] 30 (128/87:ℚ) (130/87:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 30 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [29,5,3,7] [29,3] 30 30 5,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r135 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,31,23,5,3,7] [47,31,23,5] 48 (262144/167555:ℚ) (53248/33511:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 53 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,31,23,5,3,7] [47,31,23,5] 48 53 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r134 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,23,5,3,7] [31,23,5,3] 32 (16384/10695:ℚ) (3328/2139:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 49 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,23,5,3,7] [31,23,5,3] 32 49 6,x∈([47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r135 hn
  convert descend mem sub ex least dem low high [31,23,5] [47,31,23,5] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r133 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,29,23,5,3,7] [31,29,23] 32 (32768/20677:ℚ) (33280/20677:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 47 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,29,23,5,3,7] [31,29,23] 32 47 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r132 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [29,23,5,3,7] [29,23] 30 (1024/667:ℚ) (1040/667:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 33 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [29,23,5,3,7] [29,23] 30 33 6,x∈([31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r133 hn
  convert descend mem sub ex least dem low high [29,23] [31,29,23] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r131 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [23,5,3,7] [23,5,3] 24 (512/345:ℚ) (104/69:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 36 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [23,5,3,7] [23,5,3] 24 36 6,x∈([29,31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r132 hn
    convert descend mem sub ex least dem low high [23] [29,23] 15 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r134 hn
    convert descend mem sub ex least dem low high [23,5,3] [31,23,5,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r130 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,31,19,5,3,7] [47,31,19,3] 48 (131072/83049:ℚ) (133120/83049:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 55 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,31,19,5,3,7] [47,31,19,3] 48 55 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r129 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,37,31,19,5,3,7] [61,47,37,3] 62 (524288/318237:ℚ) (532480/318237:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 68 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,37,31,19,5,3,7] [61,47,37,3] 62 68 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,37,31,19,5,3,7] [47,37,31,3] 48 (262144/161727:ℚ) (266240/161727:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 62 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,37,31,19,5,3,7] [47,37,31,3] 48 62 6,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r129 hn
  convert descend mem sub ex least dem low high [47,37,3] [61,47,37,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r127 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,31,19,5,3,7] [37,31,3,3] 38 (16384/10323:ℚ) (16640/10323:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 56 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,31,19,5,3,7] [37,31,3,3] 38 56 6,x∈([47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r128 hn
  convert descend mem sub ex least dem low high [37,31,3] [47,37,31,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r126 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,19,5,3,7] [31,19,3,3] 32 (8192/5301:ℚ) (8320/5301:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 50 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,19,5,3,7] [31,19,3,3] 32 50 6,x∈([37,47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r127 hn
    convert descend mem sub ex least dem low high [31,3,3] [37,31,3,3] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r130 hn
    convert descend mem sub ex least dem low high [31,19,3] [47,31,19,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r125 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,37,23,19,5,3,7] [47,37,23] 48 (65536/39997:ℚ) (66560/39997:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 55 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,37,23,19,5,3,7] [47,37,23] 48 55 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r124 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,23,19,5,3,7] [37,23,3] 38 (4096/2553:ℚ) (4160/2553:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 50 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,23,19,5,3,7] [37,23,3] 38 50 6,x∈([47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r125 hn
  convert descend mem sub ex least dem low high [37,23] [47,37,23] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r123 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,31,23,19,5,3,7] [61,47,23,19] 62 (2097152/1252879:ℚ) (2129920/1252879:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 75 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,31,23,19,5,3,7] [61,47,23,19] 62 75 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r122 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,31,23,19,5,3,7] [47,31,23,19] 48 (1048576/636709:ℚ) (1064960/636709:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 68 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,31,23,19,5,3,7] [47,31,23,19] 48 68 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r123 hn
  convert descend mem sub ex least dem low high [47,23,19] [61,47,23,19] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
