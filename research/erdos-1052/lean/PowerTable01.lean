import PowerTable00
/-! Finite residual prime-power cases. -/
namespace UnitaryResearch.ThreePowerTree
open UnitaryResearch.PowerSlotRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r121 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,37,31,23,19,5,3,7] [73,61,23,3] 74 (524288/307257:ℚ) (532480/307257:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 85 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,37,31,23,19,5,3,7] [73,61,23,3] 74 85 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r120 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,37,31,23,19,5,3,7] [61,37,23,3] 62 (262144/155733:ℚ) (266240/155733:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 77 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,37,31,23,19,5,3,7] [61,37,23,3] 62 77 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r121 hn
  convert descend mem sub ex least dem low high [61,23,3] [73,61,23,3] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r119 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,47,37,31,23,19,5,3,7] [73,47,31,23] 74 (4194304/2446303:ℚ) (4259840/2446303:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 87 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,47,37,31,23,19,5,3,7] [73,47,31,23] 74 87 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r118 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,61,47,37,31,23,19,5,3,7] [73,61,47,23] 74 (8388608/4813693:ℚ) (8519680/4813693:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 99 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,61,47,37,31,23,19,5,3,7] [73,61,47,23] 74 99 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r117 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,37,31,23,19,5,3,7] [61,47,37,23] 62 (4194304/2439817:ℚ) (4259840/2439817:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 89 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,37,31,23,19,5,3,7] [61,47,37,23] 62 89 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r118 hn
  convert descend mem sub ex least dem low high [61,47,23] [73,61,47,23] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r116 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,37,31,23,19,5,3,7] [47,37,31,23] 48 (2097152/1239907:ℚ) (2129920/1239907:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 80 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,37,31,23,19,5,3,7] [47,37,31,23] 48 80 7,x∈([61,73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r117 hn
    convert descend mem sub ex least dem low high [47,37,23] [61,47,37,23] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r119 hn
    convert descend mem sub ex least dem low high [47,31,23] [73,47,31,23] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r115 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,31,23,19,5,3,7] [37,31,23,3] 38 (131072/79143:ℚ) (133120/79143:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 70 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,31,23,19,5,3,7] [37,31,23,3] 38 70 7,x∈([47,61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r116 hn
    convert descend mem sub ex least dem low high [37,31,23] [47,37,31,23] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r120 hn
    convert descend mem sub ex least dem low high [37,23,3] [61,37,23,3] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r114 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,23,19,5,3,7] [31,23,19,3] 32 (65536/40641:ℚ) (66560/40641:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 61 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,23,19,5,3,7] [31,23,19,3] 32 61 6,x∈([37,47] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r115 hn
    convert descend mem sub ex least dem low high [31,23,3] [37,31,23,3] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r122 hn
    convert descend mem sub ex least dem low high [31,23,19] [47,31,23,19] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r113 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [23,19,5,3,7] [23,19,3] 24 (2048/1311:ℚ) (2080/1311:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 44 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [23,19,5,3,7] [23,19,3] 24 44 6,x∈([31,37] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r114 hn
    convert descend mem sub ex least dem low high [23,19,3] [31,23,19,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r124 hn
    convert descend mem sub ex least dem low high [23,3] [37,23,3] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r112 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [19,5,3,7] [19,3,3] 20 (256/171:ℚ) (260/171:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 37 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [19,5,3,7] [19,3,3] 20 37 6,x∈([23,31] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r113 hn
    convert descend mem sub ex least dem low high [19,3] [23,19,3] 3 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r126 hn
    convert descend mem sub ex least dem low high [19,3,3] [31,19,3,3] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r111 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,19,17,5,3,7] [37,17] 38 (1024/629:ℚ) (1040/629:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 43 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,19,17,5,3,7] [37,17] 38 43 6,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r110 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [73,67,61,37,31,19,17,5,3,7] [73,67,61] 74 (524288/298351:ℚ) (532480/298351:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 89 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [73,67,61,37,31,19,17,5,3,7] [73,67,61] 74 89 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r109 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [67,61,37,31,19,17,5,3,7] [67,61,37] 68 (262144/151219:ℚ) (266240/151219:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 79 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [67,61,37,31,19,17,5,3,7] [67,61,37] 68 79 7,x∈([73] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r110 hn
  convert descend mem sub ex least dem low high [67,61] [73,67,61] 37 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r108 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,37,31,19,17,5,3,7] [61,37,17] 62 (65536/38369:ℚ) (66560/38369:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 71 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,37,31,19,17,5,3,7] [61,37,17] 62 71 7,x∈([67] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r109 hn
  convert descend mem sub ex least dem low high [61,37] [67,61,37] 17 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r107 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [37,31,19,17,5,3,7] [37,31,17] 38 (32768/19499:ℚ) (33280/19499:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 64 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [37,31,19,17,5,3,7] [37,31,17] 38 64 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r108 hn
  convert descend mem sub ex least dem low high [37,17] [61,37,17] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r106 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [31,19,17,5,3,7] [31,19,17] 32 (16384/10013:ℚ) (16640/10013:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 55 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [31,19,17,5,3,7] [31,19,17] 32 55 6,x∈([37] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r107 hn
  convert descend mem sub ex least dem low high [31,17] [37,31,17] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r105 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [19,17,5,3,7] [19,17] 20 (512/323:ℚ) (520/323:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 38 6 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [19,17,5,3,7] [19,17] 20 38 6,x∈([31,37] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with hit | hit
  · subst q
    apply r106 hn
    convert descend mem sub ex least dem low high [19,17] [31,19,17] 1 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num
  · subst q
    apply r111 hn
    convert descend mem sub ex least dem low high [17] [37,17] 19 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r104 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [17,5,3,7] [17,5] 18 (128/85:ℚ) (26/17:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 31 5 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [17,5,3,7] [17,5] 18 31 5,x∈([19] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r105 hn
  convert descend mem sub ex least dem low high [17] [19,17] 5 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

theorem r103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [61,47,31,11,5,3,7] [61,47,11,5] 62 (262144/157685:ℚ) (53248/31537:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 72 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [61,47,31,11,5,3,7] [61,47,11,5] 62 72 7,x∈([] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp at hit

theorem r102 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n [47,31,11,5,3,7] [47,31,11,5] 48 (131072/80135:ℚ) (26624/16027:ℚ)) : False := by
  obtain ⟨P,q,hit,mem,sub,ex,least,dem,low,high⟩ := UnitaryResearch.PowerSlotRules.choose hn st 65 7 (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with eq | eq | eq | eq <;> subst p <;> norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have incl : ∀ x∈options [47,31,11,5,3,7] [47,31,11,5] 48 65 7,x∈([61] : List ℕ) := by decide +kernel
  replace hit := incl q hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  subst q
  apply r103 hn
  convert descend mem sub ex least dem low high [47,11,5] [61,47,11,5] 31 (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl using 1 <;> norm_num

end UnitaryResearch.ThreePowerTree
