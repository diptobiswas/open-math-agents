import ComponentTable02

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r839 {n : ℕ} (h : High n) (st : State n [16381,12799,8191,61,43,31,25,13,11,7,3] [16381,12799,61,43] 16382) : False := by
  apply step h st 35965 16 [] [20983,31231,32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r840 h child
  · subst p; exact r842 h child
  · subst p; exact r844 h child

theorem r838 {n : ℕ} (h : High n) (st : State n [12799,8191,61,43,31,25,13,11,7,3] [12799,8191,61,43] 12800) : False := by
  apply step h st 30403 15 [] [16381,20983]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r839 h child
  · subst p; exact r845 h child

theorem r837 {n : ℕ} (h : High n) (st : State n [32761,16381,8599,8191,61,43,31,25,13,11,7,3] [32761,8599,61] 32762) : False := by
  apply step h st 37739 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r836 {n : ℕ} (h : High n) (st : State n [32761,31231,16381,8599,8191,61,43,31,25,13,11,7,3] [32761,31231,8599] 32762) : False := by
  apply step h st 42926 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r835 {n : ℕ} (h : High n) (st : State n [31231,16381,8599,8191,61,43,31,25,13,11,7,3] [31231,16381,8599] 31232) : False := by
  apply step h st 37953 16 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r836 h child

theorem r834 {n : ℕ} (h : High n) (st : State n [16381,8599,8191,61,43,31,25,13,11,7,3] [16381,8599,61] 16382) : False := by
  apply step h st 33841 16 [593] [31231,32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r835 h child
  · subst p; exact r837 h child

theorem r833 {n : ℕ} (h : High n) (st : State n [8599,8191,61,43,31,25,13,11,7,3] [8599,8191,61] 8600) : False := by
  apply step h st 28047 15 [593] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r834 h child

theorem r832 {n : ℕ} (h : High n) (st : State n [8191,61,43,31,25,13,11,7,3] [8191,61,43,25] 8192) : False := by
  apply step h st 25380 15 [] [8599,12799,16381,20983]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r833 h child
  · subst p; exact r838 h child
  · subst p; exact r846 h child
  · subst p; exact r848 h child

theorem r831 {n : ℕ} (h : High n) (st : State n [12799,5503,61,43,31,25,13,11,7,3] [12799,5503,61] 12800) : False := by
  apply step h st 29844 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r830 {n : ℕ} (h : High n) (st : State n [31231,8191,5503,61,43,31,25,13,11,7,3] [31231,8191,5503,25] 31232) : False := by
  apply step h st 46312 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r829 {n : ℕ} (h : High n) (st : State n [51199,16381,8191,5503,61,43,31,25,13,11,7,3] [51199,16381,5503,61] 51200) : False := by
  apply step h st 56992 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r828 {n : ℕ} (h : High n) (st : State n [48799,16381,8191,5503,61,43,31,25,13,11,7,3] [48799,16381,5503] 48800) : False := by
  apply step h st 48800 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r827 {n : ℕ} (h : High n) (st : State n [65521,51199,32761,16381,8191,5503,61,43,31,25,13,11,7,3] [65521,51199,5503,61] 65522) : False := by
  apply step h st 72828 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r826 {n : ℕ} (h : High n) (st : State n [51199,32761,16381,8191,5503,61,43,31,25,13,11,7,3] [51199,32761,5503,61] 51200) : False := by
  apply step h st 66654 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r827 h child

theorem r825 {n : ℕ} (h : High n) (st : State n [48799,32761,16381,8191,5503,61,43,31,25,13,11,7,3] [48799,32761,5503] 48800) : False := by
  apply step h st 55843 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r824 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,5503,61,43,31,25,13,11,7,3] [32761,5503,61,25] 32762) : False := by
  apply step h st 60131 16 [] [48799,51199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r825 h child
  · subst p; exact r826 h child

theorem r823 {n : ℕ} (h : High n) (st : State n [51199,31231,16381,8191,5503,61,43,31,25,13,11,7,3] [51199,31231,16381,5503] 51200) : False := by
  apply step h st 67212 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r822 {n : ℕ} (h : High n) (st : State n [65521,32761,31231,16381,8191,5503,61,43,31,25,13,11,7,3] [65521,31231,5503,25] 65522) : False := by
  apply step h st 78800 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r821 {n : ℕ} (h : High n) (st : State n [65521,51199,32761,31231,16381,8191,5503,61,43,31,25,13,11,7,3] [65521,51199,31231,5503] 65522) : False := by
  apply step h st 90393 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r820 {n : ℕ} (h : High n) (st : State n [51199,32761,31231,16381,8191,5503,61,43,31,25,13,11,7,3] [51199,32761,31231,5503] 51200) : False := by
  apply step h st 81073 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r821 h child

theorem r819 {n : ℕ} (h : High n) (st : State n [32761,31231,16381,8191,5503,61,43,31,25,13,11,7,3] [32761,31231,5503,25] 32762) : False := by
  apply step h st 71622 17 [] [51199,65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r820 h child
  · subst p; exact r822 h child

theorem r818 {n : ℕ} (h : High n) (st : State n [31231,16381,8191,5503,61,43,31,25,13,11,7,3] [31231,16381,5503,25] 31232) : False := by
  apply step h st 60585 16 [] [32761,51199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r819 h child
  · subst p; exact r823 h child

theorem r817 {n : ℕ} (h : High n) (st : State n [16381,8191,5503,61,43,31,25,13,11,7,3] [16381,5503,61,25] 16382) : False := by
  apply step h st 52154 16 [] [31231,32761,48799,51199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r818 h child
  · subst p; exact r824 h child
  · subst p; exact r828 h child
  · subst p; exact r829 h child

theorem r816 {n : ℕ} (h : High n) (st : State n [31231,12799,8191,5503,61,43,31,25,13,11,7,3] [31231,12799,8191,5503] 31232) : False := by
  apply step h st 66303 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r815 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [65521,12799,5503,61] 65522) : False := by
  apply step h st 113020 17 [6023] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r814 {n : ℕ} (h : High n) (st : State n [32761,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [32761,12799,5503,61] 32762) : False := by
  apply step h st 98816 17 [] [65521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r815 h child

theorem r813 {n : ℕ} (h : High n) (st : State n [131071,32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [131071,32761,31231,12799,5503] 131072) : False := by
  apply step h st 171169 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r812 {n : ℕ} (h : High n) (st : State n [131071,65521,32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [131071,65521,31231,12799,5503] 131072) : False := by
  apply step h st 210436 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r811 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [131071,131041,31231,12799,5503] 131072) : False := by
  apply step h st 237702 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r810 {n : ℕ} (h : High n) (st : State n [131041,65521,32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [131041,31231,12799,5503] 131042) : False := by
  apply step h st 180379 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r811 h child

theorem r809 {n : ℕ} (h : High n) (st : State n [65521,32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [65521,31231,12799,5503] 65522) : False := by
  apply step h st 161817 18 [6023] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r810 h child
  · subst p; exact r812 h child

theorem r808 {n : ℕ} (h : High n) (st : State n [32761,31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [32761,31231,12799,5503] 32762) : False := by
  apply step h st 134198 18 [6023] [65521,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r809 h child
  · subst p; exact r813 h child

theorem r807 {n : ℕ} (h : High n) (st : State n [31231,16381,12799,8191,5503,61,43,31,25,13,11,7,3] [31231,16381,12799,5503] 31232) : False := by
  apply step h st 100048 17 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r808 h child

theorem r806 {n : ℕ} (h : High n) (st : State n [16381,12799,8191,5503,61,43,31,25,13,11,7,3] [16381,12799,5503,61] 16382) : False := by
  apply step h st 78967 17 [] [31231,32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r807 h child
  · subst p; exact r814 h child

theorem r805 {n : ℕ} (h : High n) (st : State n [12799,8191,5503,61,43,31,25,13,11,7,3] [12799,8191,5503,61] 12800) : False := by
  apply step h st 56337 16 [] [16381,31231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r806 h child
  · subst p; exact r816 h child

theorem r804 {n : ℕ} (h : High n) (st : State n [8191,5503,61,43,31,25,13,11,7,3] [8191,5503,61,25] 8192) : False := by
  apply step h st 41219 16 [] [12799,16381,31231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r805 h child
  · subst p; exact r817 h child
  · subst p; exact r830 h child

theorem r803 {n : ℕ} (h : High n) (st : State n [5503,61,43,31,25,13,11,7,3] [5503,61,25] 5504) : False := by
  apply step h st 24201 15 [211] [8191,12799]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r804 h child
  · subst p; exact r831 h child

theorem r802 {n : ℕ} (h : High n) (st : State n [24391,3049,61,43,31,25,13,11,7,3] [24391,43] 24392) : False := by
  apply step h st 35400 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r801 {n : ℕ} (h : High n) (st : State n [131071,97561,48781,24391,8191,3049,61,43,31,25,13,11,7,3] [131071,97561,8191,43] 131072) : False := by
  apply step h st 183099 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r800 {n : ℕ} (h : High n) (st : State n [97561,48781,24391,8191,3049,61,43,31,25,13,11,7,3] [97561,8191,43] 97562) : False := by
  apply step h st 136673 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r801 h child

theorem r799 {n : ℕ} (h : High n) (st : State n [48781,24391,8191,3049,61,43,31,25,13,11,7,3] [48781,8191,43] 48782) : False := by
  apply step h st 119879 17 [1061] [97561]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r800 h child

theorem r798 {n : ℕ} (h : High n) (st : State n [24391,8191,3049,61,43,31,25,13,11,7,3] [24391,8191,43] 24392) : False := by
  apply step h st 96231 17 [1061] [48781]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r799 h child

theorem r797 {n : ℕ} (h : High n) (st : State n [131071,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,32761,3049,43] 131072) : False := by
  apply step h st 262480 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r796 {n : ℕ} (h : High n) (st : State n [131071,65521,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,65521,3049,43] 131072) : False := by
  apply step h st 394016 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r795 {n : ℕ} (h : High n) (st : State n [524287,131071,131041,65521,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,131071,131041,3049,43] 524288) : False := by
  apply step h st 669307 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r794 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,131041,3049,43] 131072) : False := by
  apply step h st 525751 20 [1913] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r795 h child

theorem r793 {n : ℕ} (h : High n) (st : State n [131041,65521,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [131041,3049,43] 131042) : False := by
  apply step h st 328366 19 [1913] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r794 h child

theorem r792 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,8191,3049,61,43,31,25,13,11,7,3] [65521,3049,43] 65522) : False := by
  apply step h st 262571 19 [1061] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r793 h child
  · subst p; exact r796 h child

theorem r791 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,3049,61,43,31,25,13,11,7,3] [32761,3049,43] 32762) : False := by
  apply step h st 187452 18 [1061] [65521,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r792 h child
  · subst p; exact r797 h child

theorem r790 {n : ℕ} (h : High n) (st : State n [195127,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195127,16381,43] 195128) : False := by
  apply step h st 264914 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r789 {n : ℕ} (h : High n) (st : State n [195127,131071,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195127,131071,16381,43] 195128) : False := by
  apply step h st 398424 19 [13457] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r788 {n : ℕ} (h : High n) (st : State n [131071,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,24391,16381,43] 131072) : False := by
  apply step h st 340488 19 [] [195127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r789 h child

theorem r787 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,131071,48781,16381,43] 1048574) : False := by
  apply step h st 1178154 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r786 {n : ℕ} (h : High n) (st : State n [524287,131071,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,131071,48781,16381,43] 524288) : False := by
  apply step h st 1090626 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r787 h child

theorem r785 {n : ℕ} (h : High n) (st : State n [131071,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,48781,16381,43] 131072) : False := by
  apply step h st 813890 20 [27589] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r786 h child

theorem r784 {n : ℕ} (h : High n) (st : State n [1048573,524287,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,97561,16381,43] 1048574) : False := by
  apply step h st 1295550 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r783 {n : ℕ} (h : High n) (st : State n [524287,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,97561,16381,43] 524288) : False := by
  apply step h st 1174611 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r784 h child

theorem r782 {n : ℕ} (h : High n) (st : State n [1560967,524287,195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1560967,524287,16381,43] 1560968) : False := by
  apply step h st 2696318 22 [8999] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r781 {n : ℕ} (h : High n) (st : State n [3121933,1560967,1048573,524287,195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [3121933,1048573,16381,43] 3121934) : False := by
  apply step h st 3777715 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r780 {n : ℕ} (h : High n) (st : State n [1560967,1048573,524287,195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1560967,1048573,16381,43] 1560968) : False := by
  apply step h st 3431672 22 [8999] [3121933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r781 h child

theorem r779 {n : ℕ} (h : High n) (st : State n [1048573,524287,195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,195121,16381,43] 1048574) : False := by
  apply step h st 2900326 22 [8999] [1560967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r780 h child

theorem r778 {n : ℕ} (h : High n) (st : State n [524287,195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,195121,16381,43] 524288) : False := by
  apply step h st 2357035 22 [8999] [1048573,1560967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r779 h child
  · subst p; exact r782 h child

theorem r777 {n : ℕ} (h : High n) (st : State n [195121,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195121,16381,43] 195122) : False := by
  apply step h st 1428880 21 [1081,27589] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r778 h child

theorem r776 {n : ℕ} (h : High n) (st : State n [4194271,524287,131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [4194271,524287,97561,16381,43] 4194272) : False := by
  apply step h st 5961733 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.ComponentTable
