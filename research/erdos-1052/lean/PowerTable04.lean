import PowerTable03
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r61 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,47,37,31,19,11,5,3,7] [73,47,31,11] 74 (2097152/1169971:ℚ) (2129920/1169971:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 128 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,47,37,31,19,11,5,3,7] [73,47,31,11] 74 128 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r62 hn
  convert descend mem sub ex least dem low high [73,47,31,11] [127,73,47,31,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r60 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,47,37,31,19,11,5,3,7] [127,61,47,37,11] 128 (268435456/148192363:ℚ) (272629760/148192363:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 168 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,47,37,31,19,11,5,3,7] [127,61,47,37,11] 128 168 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r59 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,61,47,37,31,19,11,5,3,7] [127,73,61,47,11] 128 (536870912/292379527:ℚ) (545259520/292379527:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 201 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,61,47,37,31,19,11,5,3,7] [127,73,61,47,11] 128 201 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r58 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,47,37,31,19,11,5,3,7] [73,61,47,11] 74 (4194304/2302201:ℚ) (4259840/2302201:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 155 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,47,37,31,19,11,5,3,7] [73,61,47,11] 74 155 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r59 hn
  convert descend mem sub ex least dem low high [73,61,47,11] [127,73,61,47,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r57 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,37,31,19,11,5,3,7] [61,47,37,11] 62 (2097152/1166869:ℚ) (2129920/1166869:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 132 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,37,31,19,11,5,3,7] [61,47,37,11] 62 132 8,x∈([73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r58 hn
    convert descend mem sub ex least dem low high [61,47,11] [73,61,47,11] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r60 hn
    convert descend mem sub ex least dem low high [61,47,37,11] [127,61,47,37,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r56 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,37,31,19,11,5,3,7] [47,37,31,11] 48 (1048576/592999:ℚ) (1064960/592999:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 112 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,37,31,19,11,5,3,7] [47,37,31,11] 48 112 7,x∈([61,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r57 hn
    convert descend mem sub ex least dem low high [47,37,11] [61,47,37,11] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r61 hn
    convert descend mem sub ex least dem low high [47,31,11] [73,47,31,11] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r55 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,43,37,31,19,11,5,3,7] [127,73,43,31,3] 128 (67108864/37074729:ℚ) (68157440/37074729:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 167 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,43,37,31,19,11,5,3,7] [127,73,43,31,3] 128 167 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r54 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,43,37,31,19,11,5,3,7] [73,43,31,3] 74 (524288/291927:ℚ) (532480/291927:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 131 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,43,37,31,19,11,5,3,7] [73,43,31,3] 74 131 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r55 hn
  convert descend mem sub ex least dem low high [73,43,31,3] [127,73,43,31,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r53 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,43,37,31,19,11,5,3,7] [127,61,43,37,3] 128 (67108864/36976431:ℚ) (68157440/36976431:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 172 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,43,37,31,19,11,5,3,7] [127,61,43,37,3] 128 172 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r52 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [191,127,73,61,43,37,31,19,11,5,3,7] [191,127,73,61,43] 192 (8589934592/4644706103:ℚ) (8724152320/4644706103:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 224 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [191,127,73,61,43,37,31,19,11,5,3,7] [191,127,73,61,43] 192 224 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r51 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,61,43,37,31,19,11,5,3,7] [127,73,61,43,3] 128 (134217728/72953499:ℚ) (136314880/72953499:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 207 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,61,43,37,31,19,11,5,3,7] [127,73,61,43,3] 128 207 8,x∈([191] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r52 hn
  convert descend mem sub ex least dem low high [127,73,61,43] [191,127,73,61,43] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r50 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,43,37,31,19,11,5,3,7] [73,61,43,3] 74 (1048576/574437:ℚ) (1064960/574437:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 159 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,43,37,31,19,11,5,3,7] [73,61,43,3] 74 159 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r51 hn
  convert descend mem sub ex least dem low high [73,61,43,3] [127,73,61,43,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r49 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,37,31,19,11,5,3,7] [61,43,37,3] 62 (524288/291153:ℚ) (532480/291153:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 135 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,37,31,19,11,5,3,7] [61,43,37,3] 62 135 8,x∈([73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r50 hn
    convert descend mem sub ex least dem low high [61,43,3] [73,61,43,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r53 hn
    convert descend mem sub ex least dem low high [61,43,37,3] [127,61,43,37,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r48 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,47,43,37,31,19,11,5,3,7] [127,47,43,37,31] 128 (536870912/294397049:ℚ) (545259520/294397049:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 183 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,47,43,37,31,19,11,5,3,7] [127,47,43,37,31] 128 183 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r47 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,47,43,37,31,19,11,5,3,7] [127,73,47,43,31] 128 (1073741824/580837421:ℚ) (1090519040/580837421:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 222 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,47,43,37,31,19,11,5,3,7] [127,73,47,43,31] 128 222 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r46 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,47,43,37,31,19,11,5,3,7] [73,47,43,31] 74 (8388608/4573523:ℚ) (8519680/4573523:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 170 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,47,43,37,31,19,11,5,3,7] [73,47,43,31] 74 170 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r47 hn
  convert descend mem sub ex least dem low high [73,47,43,31] [127,73,47,43,31] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r45 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,47,43,37,31,19,11,5,3,7] [127,61,47,43,37] 128 (1073741824/579297419:ℚ) (1090519040/579297419:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 232 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,47,43,37,31,19,11,5,3,7] [127,61,47,43,37] 128 232 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r44 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,61,47,43,37,31,19,11,5,3,7] [127,73,61,47,43] 128 (2147483648/1142938151:ℚ) (2181038080/1142938151:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 299 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,61,47,43,37,31,19,11,5,3,7] [127,73,61,47,43] 128 299 9,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r43 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,47,43,37,31,19,11,5,3,7] [73,61,47,43] 74 (16777216/8999513:ℚ) (17039360/8999513:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 220 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,47,43,37,31,19,11,5,3,7] [73,61,47,43] 74 220 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r44 hn
  convert descend mem sub ex least dem low high [73,61,47,43] [127,73,61,47,43] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r42 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,43,37,31,19,11,5,3,7] [61,47,43,37] 62 (8388608/4561397:ℚ) (8519680/4561397:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 176 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,43,37,31,19,11,5,3,7] [61,47,43,37] 62 176 8,x∈([73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r43 hn
    convert descend mem sub ex least dem low high [61,47,43] [73,61,47,43] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r45 hn
    convert descend mem sub ex least dem low high [61,47,43,37] [127,61,47,43,37] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
