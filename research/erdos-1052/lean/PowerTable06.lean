import PowerTable05
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r21 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,37,31,23,19,11,5,3,7] [127,61,37,23,11] 128 (134217728/72519667:ℚ) (136314880/72519667:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 226 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,37,31,23,19,11,5,3,7] [127,61,37,23,11] 128 226 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r20 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,61,37,31,23,19,11,5,3,7] [127,73,61,23,11] 128 (268435456/143079343:ℚ) (272629760/143079343:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 290 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,61,37,31,23,19,11,5,3,7] [127,73,61,23,11] 128 290 9,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,37,31,23,19,11,5,3,7] [73,61,23,11] 74 (2097152/1126609:ℚ) (2129920/1126609:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 214 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,37,31,23,19,11,5,3,7] [73,61,23,11] 74 214 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r20 hn
  convert descend mem sub ex least dem low high [73,61,23,11] [127,73,61,23,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r18 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,37,31,23,19,11,5,3,7] [61,37,23,11] 62 (1048576/571021:ℚ) (1064960/571021:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 173 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,37,31,23,19,11,5,3,7] [61,37,23,11] 62 173 8,x∈([73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r19 hn
    convert descend mem sub ex least dem low high [61,23,11] [73,61,23,11] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r21 hn
    convert descend mem sub ex least dem low high [61,37,23,11] [127,61,37,23,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,43,37,31,23,19,11,5,3,7] [127,43,37,31,23] 128 (268435456/144066641:ℚ) (272629760/144066641:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 254 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,43,37,31,23,19,11,5,3,7] [127,43,37,31,23] 128 254 8,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,43,37,31,23,19,11,5,3,7] [127,73,43,31,23] 128 (536870912/284239589:ℚ) (545259520/284239589:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 336 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,43,37,31,23,19,11,5,3,7] [127,73,43,31,23] 128 336 9,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,43,37,31,23,19,11,5,3,7] [73,43,31,23] 74 (4194304/2238107:ℚ) (4259840/2238107:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 243 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,43,37,31,23,19,11,5,3,7] [73,43,31,23] 74 243 8,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r16 hn
  convert descend mem sub ex least dem low high [73,43,31,23] [127,73,43,31,23] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,61,43,37,31,23,19,11,5,3,7] [127,61,43,37,23] 128 (536870912/283485971:ℚ) (545259520/283485971:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 359 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,61,43,37,31,23,19,11,5,3,7] [127,61,43,37,23] 128 359 9,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [487,127,73,61,43,37,31,23,19,11,5,3,7] [487,127,73,43,23] 488 (8589934592/4465312253:ℚ) (8724152320/4465312253:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 599 10 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [487,127,73,61,43,37,31,23,19,11,5,3,7] [487,127,73,43,23] 488 599 10,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [487,367,127,73,61,43,37,31,23,19,11,5,3,7] [487,367,127,73,43] 488 (137438953472/71250852037:ℚ) (139586437120/71250852037:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 678 10 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [487,367,127,73,61,43,37,31,23,19,11,5,3,7] [487,367,127,73,43] 488 678 10,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [367,127,73,61,43,37,31,23,19,11,5,3,7] [367,127,73,61,43] 368 (17179869184/8924644711:ℚ) (17448304640/8924644711:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 617 10 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [367,127,73,61,43,37,31,23,19,11,5,3,7] [367,127,73,61,43] 368 617 10,x∈([487] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r12 hn
  convert descend mem sub ex least dem low high [367,127,73,43] [487,367,127,73,43] 61 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [127,73,61,43,37,31,23,19,11,5,3,7] [127,73,61,43,23] 128 (1073741824/559310159:ℚ) (1090519040/559310159:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 551 10 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [127,73,61,43,37,31,23,19,11,5,3,7] [127,73,61,43,23] 128 551 10,x∈([367,487] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r11 hn
    convert descend mem sub ex least dem low high [127,73,61,43] [367,127,73,61,43] 23 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r13 hn
    convert descend mem sub ex least dem low high [127,73,43,23] [487,127,73,43,23] 61 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,43,37,31,23,19,11,5,3,7] [73,61,43,23] 74 (8388608/4404017:ℚ) (8519680/4404017:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 361 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,43,37,31,23,19,11,5,3,7] [73,61,43,23] 74 361 9,x∈([127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r10 hn
  convert descend mem sub ex least dem low high [73,61,43,23] [127,73,61,43,23] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,43,37,31,23,19,11,5,3,7] [61,43,37,23] 62 (4194304/2232173:ℚ) (4259840/2232173:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 257 9 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,43,37,31,23,19,11,5,3,7] [61,43,37,23] 62 257 9,x∈([73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r9 hn
    convert descend mem sub ex least dem low high [61,43,23] [73,61,43,23] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r14 hn
    convert descend mem sub ex least dem low high [61,43,37,23] [127,61,43,37,23] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [43,37,31,23,19,11,5,3,7] [43,37,31,23] 44 (2097152/1134383:ℚ) (2129920/1134383:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 191 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [43,37,31,23,19,11,5,3,7] [43,37,31,23] 44 191 8,x∈([61,73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r8 hn
    convert descend mem sub ex least dem low high [43,37,23] [61,43,37,23] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r15 hn
    convert descend mem sub ex least dem low high [43,31,23] [73,43,31,23] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r17 hn
    convert descend mem sub ex least dem low high [43,37,31,23] [127,43,37,31,23] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r6 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,31,23,19,11,5,3,7] [37,31,23,11] 38 (524288/290191:ℚ) (532480/290191:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 140 8 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,31,23,19,11,5,3,7] [37,31,23,11] 38 140 8,x∈([43,61,73,127] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit
  · subst q
    apply r7 hn
    convert descend mem sub ex least dem low high [37,31,23] [43,37,31,23] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r18 hn
    convert descend mem sub ex least dem low high [37,23,11] [61,37,23,11] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r22 hn
    convert descend mem sub ex least dem low high [31,23,11] [73,31,23,11] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r24 hn
    convert descend mem sub ex least dem low high [37,31,23,11] [127,37,31,23,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,23,19,11,5,3,7] [31,23,19,11] 32 (262144/149017:ℚ) (266240/149017:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 107 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,23,19,11,5,3,7] [31,23,19,11] 32 107 7,x∈([37,43,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r6 hn
    convert descend mem sub ex least dem low high [31,23,11] [37,31,23,11] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r25 hn
    convert descend mem sub ex least dem low high [31,23,19] [43,31,23,19] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r32 hn
    convert descend mem sub ex least dem low high [23,19,11] [61,23,19,11] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [23,19,11,5,3,7] [23,19,11] 24 (8192/4807:ℚ) (8320/4807:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 70 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [23,19,11,5,3,7] [23,19,11] 24 70 7,x∈([31,37,43] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit
  · subst q
    apply r5 hn
    convert descend mem sub ex least dem low high [23,19,11] [31,23,19,11] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r33 hn
    convert descend mem sub ex least dem low high [23,11] [37,23,11] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r37 hn
    convert descend mem sub ex least dem low high [23,19] [43,23,19] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [19,11,5,3,7] [19,11,3] 20 (1024/627:ℚ) (1040/627:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 54 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [19,11,5,3,7] [19,11,3] 20 54 6,x∈([23,31,37,43,47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit | hit
  · subst q
    apply r4 hn
    convert descend mem sub ex least dem low high [19,11] [23,19,11] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r38 hn
    convert descend mem sub ex least dem low high [19,11,3] [31,19,11,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r73 hn
    convert descend mem sub ex least dem low high [11,3] [37,11,3] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r79 hn
    convert descend mem sub ex least dem low high [19,3] [43,19,3] 11 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r81 hn
    convert descend mem sub ex least dem low high [19,11] [47,19,11] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [11,5,3,7] [11,5,3] 12 (256/165:ℚ) (52/33:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 43 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [11,5,3,7] [11,5,3] 12 43 6,x∈([19,23,29,31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit | hit | hit
  · subst q
    apply r3 hn
    convert descend mem sub ex least dem low high [11,3] [19,11,3] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r82 hn
    convert descend mem sub ex least dem low high [11,5] [23,11,5] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r91 hn
    convert descend mem sub ex least dem low high [11] [29,11] 15 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r95 hn
    convert descend mem sub ex least dem low high [11,5,3] [31,11,5,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
