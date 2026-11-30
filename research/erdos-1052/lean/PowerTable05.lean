import PowerTable04
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,43,37,31,19,11,5,3,7] [47,43,37,31] 48 (4194304/2318087:ℚ) (4259840/2318087:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 143 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,43,37,31,19,11,5,3,7] [47,43,37,31] 48 143 8,x∈([61,73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r42 hn
    convert descend mem sub ex least dem low high [47,43,37] [61,47,43,37] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r46 hn
    convert descend mem sub ex least dem low high [47,43,31] [73,47,43,31] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r48 hn
    convert descend mem sub ex least dem low high [47,43,37,31] [127,47,43,37,31] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r40 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,37,31,19,11,5,3,7] [43,37,31,3] 44 (262144/147963:ℚ) (266240/147963:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 114 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,37,31,19,11,5,3,7] [43,37,31,3] 44 114 7,x∈([47,61,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r41 hn
    convert descend mem sub ex least dem low high [43,37,31] [47,43,37,31] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r49 hn
    convert descend mem sub ex least dem low high [43,37,3] [61,43,37,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r54 hn
    convert descend mem sub ex least dem low high [43,31,3] [73,43,31,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r39 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,31,19,11,5,3,7] [37,31,11,3] 38 (65536/37851:ℚ) (66560/37851:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 94 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,31,19,11,5,3,7] [37,31,11,3] 38 94 7,x∈([43,47,61,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit
  · subst q
    apply r40 hn
    convert descend mem sub ex least dem low high [37,31,3] [43,37,31,3] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r56 hn
    convert descend mem sub ex least dem low high [37,31,11] [47,37,31,11] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r63 hn
    convert descend mem sub ex least dem low high [37,11,3] [61,37,11,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r65 hn
    convert descend mem sub ex least dem low high [31,11,3] [73,31,11,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r38 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,19,11,5,3,7] [31,19,11,3] 32 (32768/19437:ℚ) (33280/19437:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 78 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,19,11,5,3,7] [31,19,11,3] 32 78 7,x∈([37,43,47,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit
  · subst q
    apply r39 hn
    convert descend mem sub ex least dem low high [31,11,3] [37,31,11,3] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r66 hn
    convert descend mem sub ex least dem low high [31,19,3] [43,31,19,3] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r70 hn
    convert descend mem sub ex least dem low high [31,19,11] [47,31,19,11] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r72 hn
    convert descend mem sub ex least dem low high [19,11,3] [61,19,11,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r37 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,23,19,11,5,3,7] [43,23,19] 44 (32768/18791:ℚ) (33280/18791:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 83 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,23,19,11,5,3,7] [43,23,19] 44 83 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r36 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,37,23,19,11,5,3,7] [73,23,11] 74 (32768/18469:ℚ) (33280/18469:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 97 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,37,23,19,11,5,3,7] [73,23,11] 74 97 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r35 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,43,37,23,19,11,5,3,7] [73,43,23] 74 (131072/72197:ℚ) (133120/72197:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 124 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,43,37,23,19,11,5,3,7] [73,43,23] 74 124 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r34 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,37,23,19,11,5,3,7] [43,37,23] 44 (65536/36593:ℚ) (66560/36593:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 106 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,37,23,19,11,5,3,7] [43,37,23] 44 106 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r35 hn
  convert descend mem sub ex least dem low high [43,23] [73,43,23] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r33 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,23,19,11,5,3,7] [37,23,11] 38 (16384/9361:ℚ) (16640/9361:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 86 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,23,19,11,5,3,7] [37,23,11] 38 86 7,x∈([43,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r34 hn
    convert descend mem sub ex least dem low high [37,23] [43,37,23] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r36 hn
    convert descend mem sub ex least dem low high [23,11] [73,23,11] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,31,23,19,11,5,3,7] [61,23,19,11] 62 (524288/293227:ℚ) (532480/293227:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 125 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,31,23,19,11,5,3,7] [61,23,19,11] 62 125 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [151,127,43,31,23,19,11,5,3,7] [151,127,43,31,23] 152 (1073741824/587947643:ℚ) (1090519040/587947643:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 187 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [151,127,43,31,23,19,11,5,3,7] [151,127,43,31,23] 152 187 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r30 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,43,31,23,19,11,5,3,7] [127,43,31,23,19] 128 (134217728/73980167:ℚ) (136314880/73980167:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 172 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,43,31,23,19,11,5,3,7] [127,43,31,23,19] 128 172 8,x∈([151] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r31 hn
  convert descend mem sub ex least dem low high [127,43,31,23] [151,127,43,31,23] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [151,61,43,31,23,19,11,5,3,7] [151,61,43,23] 152 (16777216/9109679:ℚ) (17039360/9109679:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 180 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [151,61,43,31,23,19,11,5,3,7] [151,61,43,23] 152 180 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r28 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [151,127,61,43,31,23,19,11,5,3,7] [151,127,61,43,23] 152 (2147483648/1156929233:ℚ) (2181038080/1156929233:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 238 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [151,127,61,43,31,23,19,11,5,3,7] [151,127,61,43,23] 152 238 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r27 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,43,31,23,19,11,5,3,7] [127,61,43,23,19] 128 (268435456/145573877:ℚ) (272629760/145573877:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 214 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,43,31,23,19,11,5,3,7] [127,61,43,23,19] 128 214 8,x∈([151] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r28 hn
  convert descend mem sub ex least dem low high [127,61,43,23] [151,127,61,43,23] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r26 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,31,23,19,11,5,3,7] [61,43,23,19] 62 (2097152/1146251:ℚ) (2129920/1146251:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 164 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,31,23,19,11,5,3,7] [61,43,23,19] 62 164 8,x∈([127,151] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r27 hn
    convert descend mem sub ex least dem low high [61,43,23,19] [127,61,43,23,19] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r29 hn
    convert descend mem sub ex least dem low high [61,43,23] [151,61,43,23] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,31,23,19,11,5,3,7] [43,31,23,19] 44 (1048576/582521:ℚ) (1064960/582521:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 134 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,31,23,19,11,5,3,7] [43,31,23,19] 44 134 8,x∈([61,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r26 hn
    convert descend mem sub ex least dem low high [43,23,19] [61,43,23,19] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r30 hn
    convert descend mem sub ex least dem low high [43,31,23,19] [127,43,31,23,19] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r24 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,37,31,23,19,11,5,3,7] [127,37,31,23,11] 128 (67108864/36854257:ℚ) (68157440/36854257:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 180 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,37,31,23,19,11,5,3,7] [127,37,31,23,11] 128 180 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,37,31,23,19,11,5,3,7] [127,73,31,23,11] 128 (134217728/72712453:ℚ) (136314880/72712453:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 217 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,37,31,23,19,11,5,3,7] [127,73,31,23,11] 128 217 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r22 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,37,31,23,19,11,5,3,7] [73,31,23,11] 74 (1048576/572539:ℚ) (1064960/572539:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 166 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,37,31,23,19,11,5,3,7] [73,31,23,11] 74 166 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r23 hn
  convert descend mem sub ex least dem low high [73,31,23,11] [127,73,31,23,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
