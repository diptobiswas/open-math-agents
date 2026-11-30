import ComponentTable03

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r775 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [4194271,1048573,97561,16381,43] 4194272) : False := by
  apply step h st 10038474 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r774 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,131071,97561,16381,43] 1048574) : False := by
  apply step h st 8572892 24 [8999,178481] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r775 h child

theorem r773 {n : ℕ} (h : High n) (st : State n [524287,131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,131071,97561,16381,43] 524288) : False := by
  apply step h st 5412237 23 [8999] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r774 h child
  · subst p; exact r776 h child

theorem r772 {n : ℕ} (h : High n) (st : State n [195121,131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195121,131071,16381,43] 195122) : False := by
  exact heavy h st (by decide +kernel)

theorem r771 {n : ℕ} (h : High n) (st : State n [131071,97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,97561,16381,43] 131072) : False := by
  apply step h st 2670179 22 [8999,27589] [195121,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r772 h child
  · subst p; exact r773 h child

theorem r770 {n : ℕ} (h : High n) (st : State n [97561,48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [97561,16381,43] 97562) : False := by
  apply step h st 824845 20 [27589] [131071,195121,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r771 h child
  · subst p; exact r777 h child
  · subst p; exact r783 h child

theorem r769 {n : ℕ} (h : High n) (st : State n [48781,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [48781,16381,43] 48782) : False := by
  apply step h st 446959 19 [1061] [97561,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r770 h child
  · subst p; exact r785 h child

theorem r768 {n : ℕ} (h : High n) (st : State n [1048573,524287,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,32761,24391,43] 1048574) : False := by
  apply step h st 1264708 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r767 {n : ℕ} (h : High n) (st : State n [524287,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,32761,24391,43] 524288) : False := by
  apply step h st 1149201 21 [1039,13229] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r768 h child

theorem r766 {n : ℕ} (h : High n) (st : State n [1048573,524287,195127,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,195127,32761,43] 1048574) : False := by
  apply step h st 2750080 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r765 {n : ℕ} (h : High n) (st : State n [524287,195127,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,195127,32761,43] 524288) : False := by
  apply step h st 2256833 22 [1039] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r766 h child

theorem r764 {n : ℕ} (h : High n) (st : State n [195127,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195127,32761,43] 195128) : False := by
  apply step h st 1384172 21 [1039,13457] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r765 h child

theorem r763 {n : ℕ} (h : High n) (st : State n [4194271,524287,131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [4194271,524287,32761,24391,43] 4194272) : False := by
  apply step h st 5438589 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r762 {n : ℕ} (h : High n) (st : State n [4194271,1048573,524287,131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [4194271,1048573,32761,24391,43] 4194272) : False := by
  apply step h st 8639198 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r761 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [1048573,131071,32761,24391,43] 1048574) : False := by
  apply step h st 7531169 23 [4639,246671] [4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r762 h child

theorem r760 {n : ℕ} (h : High n) (st : State n [524287,131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [524287,131071,32761,24391,43] 524288) : False := by
  apply step h st 4977570 23 [1039,4639,13229,246671] [1048573,4194271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r761 h child
  · subst p; exact r763 h child

theorem r759 {n : ℕ} (h : High n) (st : State n [195127,131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [195127,131071,32761,43] 195128) : False := by
  exact heavy h st (by decide +kernel)

theorem r758 {n : ℕ} (h : High n) (st : State n [131071,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [131071,32761,24391,43] 131072) : False := by
  apply step h st 2542391 22 [1039,13229] [195127,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r759 h child
  · subst p; exact r760 h child

theorem r757 {n : ℕ} (h : High n) (st : State n [65521,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [65521,24391,43] 65522) : False := by
  exact heavy h st (by decide +kernel)

theorem r756 {n : ℕ} (h : High n) (st : State n [48781,32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [48781,32761,43] 48782) : False := by
  exact heavy h st (by decide +kernel)

theorem r755 {n : ℕ} (h : High n) (st : State n [32761,24391,16381,8191,3049,61,43,31,25,13,11,7,3] [32761,24391,43] 32762) : False := by
  apply step h st 809757 20 [1061,13229] [48781,65521,131071,195127,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e
  · subst p; exact r756 h child
  · subst p; exact r757 h child
  · subst p; exact r758 h child
  · subst p; exact r764 h child
  · subst p; exact r767 h child

theorem r754 {n : ℕ} (h : High n) (st : State n [24391,16381,8191,3049,61,43,31,25,13,11,7,3] [24391,16381,43] 24392) : False := by
  apply step h st 233248 18 [1061] [32761,48781,131071,195127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r755 h child
  · subst p; exact r769 h child
  · subst p; exact r788 h child
  · subst p; exact r790 h child

theorem r753 {n : ℕ} (h : High n) (st : State n [16381,8191,3049,61,43,31,25,13,11,7,3] [16381,3049,43] 16382) : False := by
  apply step h st 119232 17 [1061] [24391,32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r754 h child
  · subst p; exact r791 h child

theorem r752 {n : ℕ} (h : High n) (st : State n [8191,3049,61,43,31,25,13,11,7,3] [8191,3049,43] 8192) : False := by
  apply step h st 69007 17 [] [16381,24391]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r753 h child
  · subst p; exact r798 h child

theorem r751 {n : ℕ} (h : High n) (st : State n [195127,131071,24391,5503,3049,61,43,31,25,13,11,7,3] [195127,131071,5503] 195128) : False := by
  apply step h st 317074 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r750 {n : ℕ} (h : High n) (st : State n [131071,24391,5503,3049,61,43,31,25,13,11,7,3] [131071,24391,5503] 131072) : False := by
  apply step h st 272753 19 [] [195127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r751 h child

theorem r749 {n : ℕ} (h : High n) (st : State n [524287,131071,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [524287,131071,48781,5503] 524288) : False := by
  apply step h st 841731 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r748 {n : ℕ} (h : High n) (st : State n [131071,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [131071,48781,5503] 131072) : False := by
  apply step h st 618671 20 [] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r749 h child

theorem r747 {n : ℕ} (h : High n) (st : State n [524287,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [524287,97561,5503] 524288) : False := by
  apply step h st 859415 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r746 {n : ℕ} (h : High n) (st : State n [1560967,1048573,524287,195121,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [1560967,1048573,5503] 1560968) : False := by
  apply step h st 2033960 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r745 {n : ℕ} (h : High n) (st : State n [1048573,524287,195121,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [1048573,195121,5503] 1048574) : False := by
  apply step h st 1799485 21 [] [1560967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r746 h child

theorem r744 {n : ℕ} (h : High n) (st : State n [524287,195121,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [524287,195121,5503] 524288) : False := by
  apply step h st 1535905 21 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r745 h child

theorem r743 {n : ℕ} (h : High n) (st : State n [195121,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [195121,5503] 195122) : False := by
  apply step h st 950326 20 [1081] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r744 h child

theorem r742 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [1048573,131071,97561,5503] 1048574) : False := by
  apply step h st 3930901 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r741 {n : ℕ} (h : High n) (st : State n [524287,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [524287,131071,97561,5503] 524288) : False := by
  apply step h st 2995199 22 [] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r742 h child

theorem r740 {n : ℕ} (h : High n) (st : State n [6243871,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [6243871,131071,5503] 6243872) : False := by
  apply step h st 15908518 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r739 {n : ℕ} (h : High n) (st : State n [6243871,4194271,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [6243871,4194271,5503] 6243872) : False := by
  apply step h st 25629614 25 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r738 {n : ℕ} (h : High n) (st : State n [4194271,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [4194271,195121,5503] 4194272) : False := by
  apply step h st 18170893 25 [178481] [6243871]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r739 h child

theorem r737 {n : ℕ} (h : High n) (st : State n [67108351,1560967,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [67108351,1560967,5503] 67108352) : False := by
  apply step h st 75062944 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r736 {n : ℕ} (h : High n) (st : State n [4194271,1560967,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [4194271,1560967,5503] 4194272) : False := by
  exact heavy h st (by decide +kernel)

theorem r735 {n : ℕ} (h : High n) (st : State n [3121933,1560967,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [3121933,131071,5503] 3121934) : False := by
  exact heavy h st (by decide +kernel)

theorem r734 {n : ℕ} (h : High n) (st : State n [1560967,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [1560967,131071,5503] 1560968) : False := by
  apply step h st 67511551 27 [178481,236297] [3121933,4194271,67108351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r735 h child
  · subst p; exact r736 h child
  · subst p; exact r737 h child

theorem r733 {n : ℕ} (h : High n) (st : State n [524287,195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [524287,195121,131071,5503] 524288) : False := by
  exact heavy h st (by decide +kernel)

theorem r732 {n : ℕ} (h : High n) (st : State n [195121,131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [195121,131071,5503] 195122) : False := by
  apply step h st 12678271 24 [1081,178481] [524287,1560967,4194271,6243871]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r733 h child
  · subst p; exact r734 h child
  · subst p; exact r738 h child
  · subst p; exact r740 h child

theorem r731 {n : ℕ} (h : High n) (st : State n [131071,97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [131071,97561,5503] 131072) : False := by
  apply step h st 1690972 21 [] [195121,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r732 h child
  · subst p; exact r741 h child

theorem r730 {n : ℕ} (h : High n) (st : State n [97561,48781,24391,5503,3049,61,43,31,25,13,11,7,3] [97561,5503] 97562) : False := by
  apply step h st 590704 20 [] [131071,195121,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r731 h child
  · subst p; exact r743 h child
  · subst p; exact r747 h child

theorem r729 {n : ℕ} (h : High n) (st : State n [48781,24391,5503,3049,61,43,31,25,13,11,7,3] [48781,5503] 48782) : False := by
  apply step h st 336232 19 [] [97561,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r730 h child
  · subst p; exact r748 h child

theorem r728 {n : ℕ} (h : High n) (st : State n [24391,5503,3049,61,43,31,25,13,11,7,3] [24391,5503] 24392) : False := by
  apply step h st 180618 18 [] [48781,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r729 h child
  · subst p; exact r750 h child

theorem r727 {n : ℕ} (h : High n) (st : State n [8191,5503,3049,61,43,31,25,13,11,7,3] [8191,5503,3049] 8192) : False := by
  exact heavy h st (by decide +kernel)

theorem r726 {n : ℕ} (h : High n) (st : State n [5503,3049,61,43,31,25,13,11,7,3] [5503,3049] 5504) : False := by
  apply step h st 93798 17 [] [8191,24391]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r727 h child
  · subst p; exact r728 h child

theorem r725 {n : ℕ} (h : High n) (st : State n [3049,61,43,31,25,13,11,7,3] [3049,43] 3050) : False := by
  apply step h st 29964 15 [] [5503,8191,24391]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r726 h child
  · subst p; exact r752 h child
  · subst p; exact r802 h child

theorem r724 {n : ℕ} (h : High n) (st : State n [97549,1951,61,43,31,25,13,11,7,3] [97549,43] 97550) : False := by
  apply step h st 110746 17 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r723 {n : ℕ} (h : High n) (st : State n [131071,51199,1951,61,43,31,25,13,11,7,3] [131071,51199,1951,43] 131072) : False := by
  apply step h st 216887 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r722 {n : ℕ} (h : High n) (st : State n [249727,131071,102397,51199,1951,61,43,31,25,13,11,7,3] [249727,131071,102397,43] 249728) : False := by
  apply step h st 288752 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r721 {n : ℕ} (h : High n) (st : State n [249727,204793,131071,102397,51199,1951,61,43,31,25,13,11,7,3] [249727,204793,131071,43] 249728) : False := by
  apply step h st 327196 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r720 {n : ℕ} (h : High n) (st : State n [204793,131071,102397,51199,1951,61,43,31,25,13,11,7,3] [204793,131071,1951,43] 204794) : False := by
  apply step h st 294988 19 [] [249727]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r721 h child

theorem r719 {n : ℕ} (h : High n) (st : State n [131071,102397,51199,1951,61,43,31,25,13,11,7,3] [131071,102397,1951,43] 131072) : False := by
  apply step h st 263374 19 [] [204793,249727]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r720 h child
  · subst p; exact r722 h child

theorem r718 {n : ℕ} (h : High n) (st : State n [102397,51199,1951,61,43,31,25,13,11,7,3] [102397,1951,43] 102398) : False := by
  apply step h st 187999 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r719 h child

theorem r717 {n : ℕ} (h : High n) (st : State n [51199,1951,61,43,31,25,13,11,7,3] [51199,1951,43] 51200) : False := by
  apply step h st 158837 18 [419,1061] [102397,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r718 h child
  · subst p; exact r723 h child

theorem r716 {n : ℕ} (h : High n) (st : State n [524287,15607,1951,61,43,31,25,13,11,7,3] [524287,15607,43,25] 524288) : False := by
  apply step h st 726820 20 [1987] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r715 {n : ℕ} (h : High n) (st : State n [524287,499423,15607,1951,61,43,31,25,13,11,7,3] [524287,499423,43,25] 524288) : False := by
  apply step h st 827131 20 [1987,4289] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r714 {n : ℕ} (h : High n) (st : State n [499423,15607,1951,61,43,31,25,13,11,7,3] [499423,43,25] 499424) : False := by
  apply step h st 609187 20 [1987] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r715 h child

theorem r713 {n : ℕ} (h : High n) (st : State n [1048573,524287,131071,15607,1951,61,43,31,25,13,11,7,3] [1048573,131071,15607,43,25] 1048574) : False := by
  apply step h st 1766072 21 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r712 {n : ℕ} (h : High n) (st : State n [524287,131071,15607,1951,61,43,31,25,13,11,7,3] [524287,131071,15607,43,25] 524288) : False := by
  apply step h st 1576422 21 [1987,4289,41071] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r713 h child

end UnitaryResearch.ComponentTable
