import ComponentTable05

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r647 {n : ℕ} (h : High n) (st : State n [223,127,121,61,31,7,5,3] [223,127,121,5] 224) : False := by
  apply step h st 571 10 [] [241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r648 h child

theorem r646 {n : ℕ} (h : High n) (st : State n [277,139,127,121,61,31,7,5,3] [277,127,121] 278) : False := by
  apply step h st 679 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r645 {n : ℕ} (h : High n) (st : State n [277,241,139,127,121,61,31,7,5,3] [277,241,127] 278) : False := by
  apply step h st 943 10 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r644 {n : ℕ} (h : High n) (st : State n [241,139,127,121,61,31,7,5,3] [241,139,127] 242) : False := by
  apply step h st 704 10 [37] [277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r645 h child

theorem r643 {n : ℕ} (h : High n) (st : State n [139,127,121,61,31,7,5,3] [139,127,121] 140) : False := by
  apply step h st 546 10 [] [241,277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r644 h child
  · subst p; exact r646 h child

theorem r642 {n : ℕ} (h : High n) (st : State n [127,121,61,31,7,5,3] [127,121,7,5] 128) : False := by
  apply step h st 471 9 [] [139,223,241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r643 h child
  · subst p; exact r647 h child
  · subst p; exact r649 h child

theorem r641 {n : ℕ} (h : High n) (st : State n [121,61,31,7,5,3] [121,7,5] 122) : False := by
  apply step h st 301 9 [] [127,139,223,241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r642 h child
  · subst p; exact r650 h child
  · subst p; exact r654 h child
  · subst p; exact r656 h child

theorem r640 {n : ℕ} (h : High n) (st : State n [223,79,61,31,7,5,3] [223,79,61] 224) : False := by
  apply step h st 408 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r639 {n : ℕ} (h : High n) (st : State n [487,313,157,79,61,31,7,5,3] [487,313,7] 488) : False := by
  apply step h st 574 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r638 {n : ℕ} (h : High n) (st : State n [313,157,79,61,31,7,5,3] [313,61,7] 314) : False := by
  apply step h st 514 10 [] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r639 h child

theorem r637 {n : ℕ} (h : High n) (st : State n [487,223,157,79,61,31,7,5,3] [487,223,157] 488) : False := by
  apply step h st 620 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r636 {n : ℕ} (h : High n) (st : State n [487,313,223,157,79,61,31,7,5,3] [487,313,223] 488) : False := by
  apply step h st 773 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r635 {n : ℕ} (h : High n) (st : State n [313,223,157,79,61,31,7,5,3] [313,223,61] 314) : False := by
  apply step h st 667 10 [] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r636 h child

theorem r634 {n : ℕ} (h : High n) (st : State n [223,157,79,61,31,7,5,3] [223,157,61] 224) : False := by
  apply step h st 550 10 [] [313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r635 h child
  · subst p; exact r637 h child

theorem r633 {n : ℕ} (h : High n) (st : State n [157,79,61,31,7,5,3] [157,61,7] 158) : False := by
  apply step h st 442 9 [] [223,313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r634 h child
  · subst p; exact r638 h child

theorem r632 {n : ℕ} (h : High n) (st : State n [487,127,79,61,31,7,5,3] [487,127,79,7] 488) : False := by
  apply step h st 628 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r631 {n : ℕ} (h : High n) (st : State n [631,223,127,79,61,31,7,5,3] [631,223,127,61] 632) : False := by
  apply step h st 794 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r630 {n : ℕ} (h : High n) (st : State n [631,487,223,127,79,61,31,7,5,3] [631,487,223,127] 632) : False := by
  apply step h st 919 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r629 {n : ℕ} (h : High n) (st : State n [487,223,127,79,61,31,7,5,3] [487,223,127,79] 488) : False := by
  apply step h st 820 10 [] [631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r630 h child

theorem r628 {n : ℕ} (h : High n) (st : State n [223,127,79,61,31,7,5,3] [223,127,79,61] 224) : False := by
  apply step h st 719 10 [23] [487,631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r629 h child
  · subst p; exact r631 h child

theorem r627 {n : ℕ} (h : High n) (st : State n [487,157,127,79,61,31,7,5,3] [487,157,127,7] 488) : False := by
  apply step h st 940 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r626 {n : ℕ} (h : High n) (st : State n [853,313,157,127,79,61,31,7,5,3] [853,313,127] 854) : False := by
  apply step h st 956 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r625 {n : ℕ} (h : High n) (st : State n [487,313,157,127,79,61,31,7,5,3] [487,313,127,7] 488) : False := by
  apply step h st 1252 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r624 {n : ℕ} (h : High n) (st : State n [313,157,127,79,61,31,7,5,3] [313,127,61,7] 314) : False := by
  apply step h st 1032 11 [] [487,853]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r625 h child
  · subst p; exact r626 h child

theorem r623 {n : ℕ} (h : High n) (st : State n [487,223,157,127,79,61,31,7,5,3] [487,223,157,127] 488) : False := by
  apply step h st 1446 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r622 {n : ℕ} (h : High n) (st : State n [2503,1783,487,313,223,157,127,79,61,31,7,5,3] [2503,1783,487,127] 2504) : False := by
  apply step h st 2888 12 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r621 {n : ℕ} (h : High n) (st : State n [1783,487,313,223,157,127,79,61,31,7,5,3] [1783,487,313,127] 1784) : False := by
  apply step h st 2635 12 [89] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r622 h child

theorem r620 {n : ℕ} (h : High n) (st : State n [487,313,223,157,127,79,61,31,7,5,3] [487,313,223,127] 488) : False := by
  apply step h st 2346 12 [89] [1783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r621 h child

theorem r619 {n : ℕ} (h : High n) (st : State n [313,223,157,127,79,61,31,7,5,3] [313,223,127,61] 314) : False := by
  apply step h st 1675 11 [] [487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r620 h child

theorem r618 {n : ℕ} (h : High n) (st : State n [223,157,127,79,61,31,7,5,3] [223,157,127,61] 224) : False := by
  apply step h st 1159 11 [23] [313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r619 h child
  · subst p; exact r623 h child

theorem r617 {n : ℕ} (h : High n) (st : State n [157,127,79,61,31,7,5,3] [157,127,61,7] 158) : False := by
  apply step h st 810 10 [23] [223,313,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r618 h child
  · subst p; exact r624 h child
  · subst p; exact r627 h child

theorem r616 {n : ℕ} (h : High n) (st : State n [127,79,61,31,7,5,3] [127,79,61,7] 128) : False := by
  apply step h st 567 10 [23] [157,223,487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r617 h child
  · subst p; exact r628 h child
  · subst p; exact r632 h child

theorem r615 {n : ℕ} (h : High n) (st : State n [241,121,79,61,31,7,5,3] [241,79,7] 242) : False := by
  apply step h st 601 10 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r614 {n : ℕ} (h : High n) (st : State n [631,241,223,121,79,61,31,7,5,3] [631,241,223] 632) : False := by
  apply step h st 945 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r613 {n : ℕ} (h : High n) (st : State n [241,223,121,79,61,31,7,5,3] [241,223,79] 242) : False := by
  apply step h st 822 10 [37] [631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r614 h child

theorem r612 {n : ℕ} (h : High n) (st : State n [223,121,79,61,31,7,5,3] [223,121,79] 224) : False := by
  apply step h st 614 10 [] [241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r613 h child

theorem r611 {n : ℕ} (h : High n) (st : State n [313,157,121,79,61,31,7,5,3] [313,121,7] 314) : False := by
  apply step h st 889 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r610 {n : ℕ} (h : High n) (st : State n [313,241,157,121,79,61,31,7,5,3] [313,241,7] 314) : False := by
  apply step h st 1407 11 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r609 {n : ℕ} (h : High n) (st : State n [241,157,121,79,61,31,7,5,3] [241,157,7] 242) : False := by
  apply step h st 971 10 [37] [313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r610 h child

theorem r608 {n : ℕ} (h : High n) (st : State n [967,223,157,121,79,61,31,7,5,3] [967,223,157] 968) : False := by
  apply step h st 1120 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r607 {n : ℕ} (h : High n) (st : State n [967,313,223,157,121,79,61,31,7,5,3] [967,313,223] 968) : False := by
  apply step h st 1741 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r606 {n : ℕ} (h : High n) (st : State n [313,223,157,121,79,61,31,7,5,3] [313,223,121] 314) : False := by
  apply step h st 1476 11 [] [967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r607 h child

theorem r605 {n : ℕ} (h : High n) (st : State n [2503,313,241,223,157,121,79,61,31,7,5,3] [2503,241,223] 2504) : False := by
  apply step h st 4465 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r604 {n : ℕ} (h : High n) (st : State n [2503,1783,313,241,223,157,121,79,61,31,7,5,3] [2503,1783,241] 2504) : False := by
  apply step h st 5955 13 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r603 {n : ℕ} (h : High n) (st : State n [1783,313,241,223,157,121,79,61,31,7,5,3] [1783,313,241] 1784) : False := by
  apply step h st 4811 13 [47,89] [2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r604 h child

theorem r602 {n : ℕ} (h : High n) (st : State n [313,241,223,157,121,79,61,31,7,5,3] [313,241,223] 314) : False := by
  apply step h st 3789 12 [37,47,89] [1783,2503]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r603 h child
  · subst p; exact r605 h child

theorem r601 {n : ℕ} (h : High n) (st : State n [241,223,157,121,79,61,31,7,5,3] [241,223,157] 242) : False := by
  apply step h st 1716 11 [37] [313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r602 h child

theorem r600 {n : ℕ} (h : High n) (st : State n [223,157,121,79,61,31,7,5,3] [223,157,121] 224) : False := by
  apply step h st 1004 10 [] [241,313,967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r601 h child
  · subst p; exact r606 h child
  · subst p; exact r608 h child

theorem r599 {n : ℕ} (h : High n) (st : State n [157,121,79,61,31,7,5,3] [157,121,7] 158) : False := by
  apply step h st 693 10 [] [223,241,313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r600 h child
  · subst p; exact r609 h child
  · subst p; exact r611 h child

theorem r598 {n : ℕ} (h : High n) (st : State n [967,631,127,121,79,61,31,7,5,3] [967,631,127,7] 968) : False := by
  apply step h st 1162 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r597 {n : ℕ} (h : High n) (st : State n [631,127,121,79,61,31,7,5,3] [631,127,121,7] 632) : False := by
  apply step h st 1057 11 [] [967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r598 h child

theorem r596 {n : ℕ} (h : High n) (st : State n [631,241,127,121,79,61,31,7,5,3] [631,241,127,7] 632) : False := by
  apply step h st 1661 11 [97] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r595 {n : ℕ} (h : High n) (st : State n [241,127,121,79,61,31,7,5,3] [241,127,79,7] 242) : False := by
  apply step h st 1363 11 [37] [631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r596 h child

theorem r594 {n : ℕ} (h : High n) (st : State n [967,223,127,121,79,61,31,7,5,3] [967,223,127,79] 968) : False := by
  apply step h st 1613 11 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r593 {n : ℕ} (h : High n) (st : State n [1933,967,631,223,127,121,79,61,31,7,5,3] [1933,631,223,127] 1934) : False := by
  apply step h st 2247 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r592 {n : ℕ} (h : High n) (st : State n [1933,1783,967,631,223,127,121,79,61,31,7,5,3] [1933,1783,631,127] 1934) : False := by
  apply step h st 2511 12 [89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r591 {n : ℕ} (h : High n) (st : State n [1783,967,631,223,127,121,79,61,31,7,5,3] [1783,967,631,127] 1784) : False := by
  apply step h st 2266 12 [89] [1933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r592 h child

theorem r590 {n : ℕ} (h : High n) (st : State n [967,631,223,127,121,79,61,31,7,5,3] [967,631,223,127] 968) : False := by
  apply step h st 2049 12 [89,97] [1783,1933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r591 h child
  · subst p; exact r593 h child

theorem r589 {n : ℕ} (h : High n) (st : State n [631,223,127,121,79,61,31,7,5,3] [631,223,127,121] 632) : False := by
  apply step h st 1742 11 [97] [967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r590 h child

theorem r588 {n : ℕ} (h : High n) (st : State n [1783,241,223,127,121,79,61,31,7,5,3] [1783,241,127,79] 1784) : False := by
  apply step h st 3180 12 [47,89] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r587 {n : ℕ} (h : High n) (st : State n [1783,631,241,223,127,121,79,61,31,7,5,3] [1783,631,241,127] 1784) : False := by
  apply step h st 5477 13 [47,89,239] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r586 {n : ℕ} (h : High n) (st : State n [631,241,223,127,121,79,61,31,7,5,3] [631,241,223,127] 632) : False := by
  apply step h st 4361 13 [47,89,97,239] [1783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r587 h child

theorem r585 {n : ℕ} (h : High n) (st : State n [241,223,127,121,79,61,31,7,5,3] [241,223,127,79] 242) : False := by
  apply step h st 2769 12 [37,47,89] [631,1783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r586 h child
  · subst p; exact r588 h child

theorem r584 {n : ℕ} (h : High n) (st : State n [223,127,121,79,61,31,7,5,3] [223,127,121,79] 224) : False := by
  apply step h st 1417 11 [] [241,631,967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r585 h child
  · subst p; exact r589 h child
  · subst p; exact r594 h child

end UnitaryResearch.ComponentTable
