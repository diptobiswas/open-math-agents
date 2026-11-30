import PowerTable01
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r101 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,31,11,5,3,7] [61,43,5,3] 62 (65536/39345:ℚ) (13312/7869:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 73 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,31,11,5,3,7] [61,43,5,3] 62 73 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r100 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [59,43,31,11,5,3,7] [59,43,31] 60 (131072/78647:ℚ) (133120/78647:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 61 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [59,43,31,11,5,3,7] [59,43,31] 60 61 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r99 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [79,61,47,43,31,11,5,3,7] [79,61,47,43] 80 (16777216/9739199:ℚ) (17039360/9739199:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 91 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [79,61,47,43,31,11,5,3,7] [79,61,47,43] 80 91 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r98 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,43,31,11,5,3,7] [61,47,43,5] 62 (1048576/616405:ℚ) (212992/123281:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 83 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,43,31,11,5,3,7] [61,47,43,5] 62 83 7,x∈([79] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r99 hn
  convert descend mem sub ex least dem low high [61,47,43] [79,61,47,43] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r97 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,43,31,11,5,3,7] [47,43,31,5] 48 (524288/313255:ℚ) (106496/62651:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 75 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,43,31,11,5,3,7] [47,43,31,5] 48 75 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r98 hn
  convert descend mem sub ex least dem low high [47,43,5] [61,47,43,5] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r96 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,31,11,5,3,7] [43,31,5,3] 44 (32768/19995:ℚ) (6656/3999:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 66 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,31,11,5,3,7] [43,31,5,3] 44 66 7,x∈([47,59,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r97 hn
    convert descend mem sub ex least dem low high [43,31,5] [47,43,31,5] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r100 hn
    convert descend mem sub ex least dem low high [43,31] [59,43,31] 15 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r101 hn
    convert descend mem sub ex least dem low high [43,5,3] [61,43,5,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r95 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,11,5,3,7] [31,11,5,3] 32 (8192/5115:ℚ) (1664/1023:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 59 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,11,5,3,7] [31,11,5,3] 32 59 6,x∈([43,47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r96 hn
    convert descend mem sub ex least dem low high [31,5,3] [43,31,5,3] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r102 hn
    convert descend mem sub ex least dem low high [31,11,5] [47,31,11,5] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r94 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,31,29,11,5,3,7] [61,43,29] 62 (131072/76067:ℚ) (133120/76067:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 76 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,31,29,11,5,3,7] [61,43,29] 62 76 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r93 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,31,29,11,5,3,7] [43,31,29] 44 (65536/38657:ℚ) (66560/38657:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 68 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,31,29,11,5,3,7] [43,31,29] 44 68 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r94 hn
  convert descend mem sub ex least dem low high [43,29] [61,43,29] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r92 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,29,11,5,3,7] [31,29,11] 32 (16384/9889:ℚ) (16640/9889:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 59 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,29,11,5,3,7] [31,29,11] 32 59 6,x∈([43] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r93 hn
  convert descend mem sub ex least dem low high [31,29] [43,31,29] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r91 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [29,11,5,3,7] [29,11] 30 (512/319:ℚ) (520/319:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 40 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [29,11,5,3,7] [29,11] 30 40 6,x∈([31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r92 hn
  convert descend mem sub ex least dem low high [29,11] [31,29,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r90 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,23,11,5,3,7] [43,23,5] 44 (8192/4945:ℚ) (1664/989:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 59 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,23,11,5,3,7] [43,23,5] 44 59 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r89 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [79,61,31,23,11,5,3,7] [79,61,23,11] 80 (2097152/1219207:ℚ) (2129920/1219207:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 90 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [79,61,31,23,11,5,3,7] [79,61,23,11] 80 90 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r88 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,31,23,11,5,3,7] [61,23,11,5] 62 (131072/77165:ℚ) (26624/15433:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 82 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,31,23,11,5,3,7] [61,23,11,5] 62 82 7,x∈([79] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r89 hn
  convert descend mem sub ex least dem low high [61,23,11] [79,61,23,11] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r87 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [79,43,31,23,11,5,3,7] [79,43,31,23] 80 (4194304/2422061:ℚ) (4259840/2422061:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 94 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [79,43,31,23,11,5,3,7] [79,43,31,23] 80 94 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r86 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [79,61,43,31,23,11,5,3,7] [79,61,43,23] 80 (8388608/4765991:ℚ) (8519680/4765991:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 108 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [79,61,43,31,23,11,5,3,7] [79,61,43,23] 80 108 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r85 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,31,23,11,5,3,7] [61,43,23,5] 62 (524288/301645:ℚ) (106496/60329:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 97 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,31,23,11,5,3,7] [61,43,23,5] 62 97 7,x∈([79] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r86 hn
  convert descend mem sub ex least dem low high [61,43,23] [79,61,43,23] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r84 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,31,23,11,5,3,7] [43,31,23,5] 44 (262144/153295:ℚ) (53248/30659:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 86 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,31,23,11,5,3,7] [43,31,23,5] 44 86 7,x∈([61,79] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r85 hn
    convert descend mem sub ex least dem low high [43,23,5] [61,43,23,5] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r87 hn
    convert descend mem sub ex least dem low high [43,31,23] [79,43,31,23] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r83 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,23,11,5,3,7] [31,23,11,5] 32 (65536/39215:ℚ) (13312/7843:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 74 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,23,11,5,3,7] [31,23,11,5] 32 74 7,x∈([43,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r84 hn
    convert descend mem sub ex least dem low high [31,23,5] [43,31,23,5] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r88 hn
    convert descend mem sub ex least dem low high [23,11,5] [61,23,11,5] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r82 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [23,11,5,3,7] [23,11,5] 24 (2048/1265:ℚ) (416/253:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 52 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [23,11,5,3,7] [23,11,5] 24 52 6,x∈([31,43] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r83 hn
    convert descend mem sub ex least dem low high [23,11,5] [31,23,11,5] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r90 hn
    convert descend mem sub ex least dem low high [23,5] [43,23,5] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
