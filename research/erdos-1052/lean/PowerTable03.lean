import PowerTable02
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r81 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,19,11,5,3,7] [47,19,11] 48 (16384/9823:ℚ) (16640/9823:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 61 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,19,11,5,3,7] [47,19,11] 48 61 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r80 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,43,19,11,5,3,7] [47,43,19] 48 (65536/38399:ℚ) (66560/38399:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 71 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,43,19,11,5,3,7] [47,43,19] 48 71 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r79 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,19,11,5,3,7] [43,19,3] 44 (4096/2451:ℚ) (4160/2451:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 62 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,19,11,5,3,7] [43,19,3] 44 62 6,x∈([47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r80 hn
  convert descend mem sub ex least dem low high [43,19] [47,43,19] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r78 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,37,19,11,5,3,7] [47,37,11] 48 (32768/19129:ℚ) (33280/19129:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 73 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,37,19,11,5,3,7] [47,37,11] 48 73 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r77 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,43,37,19,11,5,3,7] [73,43,3] 74 (16384/9417:ℚ) (16640/9417:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 82 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,43,37,19,11,5,3,7] [73,43,3] 74 82 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r76 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,47,43,37,19,11,5,3,7] [73,47,43] 74 (262144/147533:ℚ) (266240/147533:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 98 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,47,43,37,19,11,5,3,7] [73,47,43] 74 98 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r75 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,43,37,19,11,5,3,7] [47,43,37] 48 (131072/74777:ℚ) (133120/74777:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 87 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,43,37,19,11,5,3,7] [47,43,37] 48 87 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r76 hn
  convert descend mem sub ex least dem low high [47,43] [73,47,43] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r74 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,37,19,11,5,3,7] [43,37,3] 44 (8192/4773:ℚ) (8320/4773:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 74 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,37,19,11,5,3,7] [43,37,3] 44 74 7,x∈([47,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r75 hn
    convert descend mem sub ex least dem low high [43,37] [47,43,37] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r77 hn
    convert descend mem sub ex least dem low high [43,3] [73,43,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r73 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,19,11,5,3,7] [37,11,3] 38 (2048/1221:ℚ) (2080/1221:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 63 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,19,11,5,3,7] [37,11,3] 38 63 6,x∈([43,47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r74 hn
    convert descend mem sub ex least dem low high [37,3] [43,37,3] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r78 hn
    convert descend mem sub ex least dem low high [37,11] [47,37,11] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r72 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,31,19,11,5,3,7] [61,19,11,3] 62 (65536/38247:ℚ) (66560/38247:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 87 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,31,19,11,5,3,7] [61,19,11,3] 62 87 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r71 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,31,19,11,5,3,7] [61,47,19,11] 62 (1048576/599203:ℚ) (1064960/599203:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 102 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,31,19,11,5,3,7] [61,47,19,11] 62 102 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r70 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,31,19,11,5,3,7] [47,31,19,11] 48 (524288/304513:ℚ) (532480/304513:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 90 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,31,19,11,5,3,7] [47,31,19,11] 48 90 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r71 hn
  convert descend mem sub ex least dem low high [47,19,11] [61,47,19,11] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r69 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,31,19,11,5,3,7] [61,43,19,3] 62 (262144/149511:ℚ) (266240/149511:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 104 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,31,19,11,5,3,7] [61,43,19,3] 62 104 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r68 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,43,31,19,11,5,3,7] [61,47,43,19] 62 (4194304/2342339:ℚ) (4259840/2342339:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 127 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,43,31,19,11,5,3,7] [61,47,43,19] 62 127 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r67 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,43,31,19,11,5,3,7] [47,43,31,19] 48 (2097152/1190369:ℚ) (2129920/1190369:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 109 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,43,31,19,11,5,3,7] [47,43,31,19] 48 109 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r68 hn
  convert descend mem sub ex least dem low high [47,43,19] [61,47,43,19] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r66 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,31,19,11,5,3,7] [43,31,19,3] 44 (131072/75981:ℚ) (133120/75981:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 91 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,31,19,11,5,3,7] [43,31,19,3] 44 91 7,x∈([47,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r67 hn
    convert descend mem sub ex least dem low high [43,31,19] [47,43,31,19] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r69 hn
    convert descend mem sub ex least dem low high [43,19,3] [61,43,19,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r65 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,37,31,19,11,5,3,7] [73,31,11,3] 74 (131072/74679:ℚ) (133120/74679:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 105 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,37,31,19,11,5,3,7] [73,31,11,3] 74 105 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r64 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,37,31,19,11,5,3,7] [73,61,11,3] 74 (262144/146949:ℚ) (266240/146949:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 122 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,37,31,19,11,5,3,7] [73,61,11,3] 74 122 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r63 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,37,31,19,11,5,3,7] [61,37,11,3] 62 (131072/74481:ℚ) (133120/74481:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 108 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,37,31,19,11,5,3,7] [61,37,11,3] 62 108 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r64 hn
  convert descend mem sub ex least dem low high [61,11,3] [73,61,11,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r62 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,47,37,31,19,11,5,3,7] [127,73,47,31,11] 128 (268435456/148586317:ℚ) (272629760/148586317:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 163 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,47,37,31,19,11,5,3,7] [127,73,47,31,11] 128 163 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

end UnitaryResearch.ThreePowerTree
