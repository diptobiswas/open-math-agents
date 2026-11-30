import ComponentTable01

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r903 {n : ℕ} (h : High n) (st : State n [32761,16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [32761,12703,7927,127,43] 32762) : False := by
  apply step h st 245993 18 [673,1061,4723] [65521,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r904 h child
  · subst p; exact r910 h child

theorem r902 {n : ℕ} (h : High n) (st : State n [16381,12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [16381,12703,7927,127,43] 16382) : False := by
  apply step h st 160118 18 [673,1061] [32761,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r903 h child
  · subst p; exact r911 h child

theorem r901 {n : ℕ} (h : High n) (st : State n [12703,8191,7927,991,397,199,127,43,31,25,13,11,7,3] [12703,8191,7927,127,43] 12704) : False := by
  apply step h st 94289 17 [191,1061] [16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r902 h child

theorem r900 {n : ℕ} (h : High n) (st : State n [8191,7927,991,397,199,127,43,31,25,13,11,7,3] [8191,7927,397,127,43] 8192) : False := by
  apply step h st 61621 16 [163,191] [12703,16381,34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r901 h child
  · subst p; exact r912 h child
  · subst p; exact r927 h child

theorem r899 {n : ℕ} (h : High n) (st : State n [7927,991,397,199,127,43,31,25,13,11,7,3] [7927,397,127,43] 7928) : False := by
  apply step h st 34358 16 [163,191] [8191,12703,34141]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r900 h child
  · subst p; exact r928 h child
  · subst p; exact r929 h child

theorem r898 {n : ℕ} (h : High n) (st : State n [12703,5503,991,397,199,127,43,31,25,13,11,7,3] [12703,5503,991,127] 12704) : False := by
  apply step h st 55815 16 [1669] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r897 {n : ℕ} (h : High n) (st : State n [131071,32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,32761,5503,991,397,127] 131072) : False := by
  apply step h st 220867 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r896 {n : ℕ} (h : High n) (st : State n [131071,65521,32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,65521,5503,991,397,127] 131072) : False := by
  apply step h st 279820 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r895 {n : ℕ} (h : High n) (st : State n [131071,131041,65521,32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,131041,5503,991,397,127] 131072) : False := by
  apply step h st 322916 19 [1913] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r894 {n : ℕ} (h : High n) (st : State n [131041,65521,32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131041,5503,991,397,127] 131042) : False := by
  apply step h st 244850 18 [] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r895 h child

theorem r893 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [65521,5503,991,397,127] 65522) : False := by
  apply step h st 216019 18 [] [131041,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r894 h child
  · subst p; exact r896 h child

theorem r892 {n : ℕ} (h : High n) (st : State n [32761,16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [32761,5503,991,397,127] 32762) : False := by
  apply step h st 174845 18 [] [65521,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r893 h child
  · subst p; exact r897 h child

theorem r891 {n : ℕ} (h : High n) (st : State n [16381,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [16381,5503,991,397,127] 16382) : False := by
  apply step h st 126589 17 [1669] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r892 h child

theorem r890 {n : ℕ} (h : High n) (st : State n [131071,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,12703,8191,5503,991,127] 131072) : False := by
  apply step h st 187593 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r889 {n : ℕ} (h : High n) (st : State n [524287,131071,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [524287,131071,16381,12703,5503,991,127] 524288) : False := by
  apply step h st 805739 20 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r888 {n : ℕ} (h : High n) (st : State n [131071,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,16381,12703,5503,991,127] 131072) : False := by
  apply step h st 659873 20 [7573,27589] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r889 h child

theorem r887 {n : ℕ} (h : High n) (st : State n [8321293,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [8321293,12703,5503,991] 8321294) : False := by
  apply step h st 9734426 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r886 {n : ℕ} (h : High n) (st : State n [8321293,2029567,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [8321293,2029567,12703,5503] 8321294) : False := by
  apply step h st 16215721 24 [178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r885 {n : ℕ} (h : High n) (st : State n [2029567,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [2029567,32761,12703,5503,127] 2029568) : False := by
  apply step h st 16275356 24 [178481,246671,759191] [8321293]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r886 h child

theorem r884 {n : ℕ} (h : High n) (st : State n [67094527,5591041,2795521,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [67094527,5591041,12703,991] 67094528) : False := by
  apply step h st 139525916 28 [131687,572213,977761] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r883 {n : ℕ} (h : High n) (st : State n [5591041,2795521,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [5591041,32761,12703,991] 5591042) : False := by
  apply step h st 118917998 27 [178481,385589,877651,977761] [67094527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r884 h child

theorem r882 {n : ℕ} (h : High n) (st : State n [2795521,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [2795521,32761,12703,991] 2795522) : False := by
  apply step h st 42892771 26 [178481,246671,877651] [5591041]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r883 h child

theorem r881 {n : ℕ} (h : High n) (st : State n [67094527,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [67094527,2029567,1397761,12703] 67094528) : False := by
  apply step h st 92405588 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r880 {n : ℕ} (h : High n) (st : State n [67094527,64946143,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [67094527,64946143,1397761,12703] 67094528) : False := by
  apply step h st 104835628 27 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r879 {n : ℕ} (h : High n) (st : State n [64946143,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [64946143,1397761,32761,12703] 64946144) : False := by
  apply step h st 92757747 27 [] [67094527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r880 h child

theorem r878 {n : ℕ} (h : High n) (st : State n [67094527,44728351,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [67094527,44728351,2029567,12703] 67094528) : False := by
  apply step h st 111622619 27 [11251] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r877 {n : ℕ} (h : High n) (st : State n [67094527,64946143,44728351,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [67094527,64946143,44728351,12703] 67094528) : False := by
  apply step h st 130282240 27 [11251] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r876 {n : ℕ} (h : High n) (st : State n [64946143,44728351,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [64946143,44728351,32761,12703] 64946144) : False := by
  apply step h st 112136889 27 [11251] [67094527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r877 h child

theorem r875 {n : ℕ} (h : High n) (st : State n [44728351,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [44728351,2029567,32761,12703] 44728352) : False := by
  apply step h st 98031657 27 [11251] [64946143,67094527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r876 h child
  · subst p; exact r878 h child

theorem r874 {n : ℕ} (h : High n) (st : State n [2795521,2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [2795521,2029567,32761,12703] 2795522) : False := by
  exact heavy h st (by decide +kernel)

theorem r873 {n : ℕ} (h : High n) (st : State n [2029567,1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [2029567,1397761,32761,12703] 2029568) : False := by
  apply step h st 82892036 27 [178481,246671] [2795521,44728351,64946143,67094527]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r874 h child
  · subst p; exact r875 h child
  · subst p; exact r879 h child
  · subst p; exact r881 h child

theorem r872 {n : ℕ} (h : High n) (st : State n [1397761,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [1397761,32761,12703,991] 1397762) : False := by
  apply step h st 18824049 25 [8513,178481,246671] [2029567,2795521]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r873 h child
  · subst p; exact r882 h child

theorem r871 {n : ℕ} (h : High n) (st : State n [524287,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [524287,32761,12703,5503,991,127] 524288) : False := by
  exact heavy h st (by decide +kernel)

theorem r870 {n : ℕ} (h : High n) (st : State n [131071,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,32761,12703,5503,991,127] 131072) : False := by
  exact heavy h st (by decide +kernel)

theorem r869 {n : ℕ} (h : High n) (st : State n [65521,32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [65521,12703,5503,991,127] 65522) : False := by
  exact heavy h st (by decide +kernel)

theorem r868 {n : ℕ} (h : High n) (st : State n [32761,16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [32761,12703,5503,991,127] 32762) : False := by
  apply step h st 10348049 24 [673,1039,7573,8513,61199,178481,246671] [65521,131071,524287,1397761,2029567,8321293]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e
  · subst p; exact r869 h child
  · subst p; exact r870 h child
  · subst p; exact r871 h child
  · subst p; exact r872 h child
  · subst p; exact r885 h child
  · subst p; exact r887 h child

theorem r867 {n : ℕ} (h : High n) (st : State n [16381,12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [16381,12703,5503,991,127] 16382) : False := by
  apply step h st 439195 19 [673,1669] [32761,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r868 h child
  · subst p; exact r888 h child

theorem r866 {n : ℕ} (h : High n) (st : State n [12703,8191,5503,991,397,199,127,43,31,25,13,11,7,3] [12703,8191,5503,991,127] 12704) : False := by
  apply step h st 150666 18 [673,1669] [16381,131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r867 h child
  · subst p; exact r890 h child

theorem r865 {n : ℕ} (h : High n) (st : State n [8191,5503,991,397,199,127,43,31,25,13,11,7,3] [8191,5503,991,397,127] 8192) : False := by
  apply step h st 81567 17 [1669] [12703,16381]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r866 h child
  · subst p; exact r891 h child

theorem r864 {n : ℕ} (h : High n) (st : State n [131071,12703,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,12703,7927,5503,127] 131072) : False := by
  apply step h st 172359 18 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r863 {n : ℕ} (h : High n) (st : State n [12703,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [12703,7927,5503,127] 12704) : False := by
  apply step h st 135051 18 [191,673] [131071]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r864 h child

theorem r862 {n : ℕ} (h : High n) (st : State n [262111,8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [262111,7927,5503,397,127] 262112) : False := by
  apply step h st 335884 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r861 {n : ℕ} (h : High n) (st : State n [262111,131071,8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [262111,131071,7927,5503,397,127] 262112) : False := by
  apply step h st 469874 19 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r860 {n : ℕ} (h : High n) (st : State n [131071,8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [131071,8191,7927,5503,397,127] 131072) : False := by
  apply step h st 422534 19 [1123,8747] [262111]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r861 h child

theorem r859 {n : ℕ} (h : High n) (st : State n [16381,8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [16381,7927,5503,397,127] 16382) : False := by
  exact heavy h st (by decide +kernel)

theorem r858 {n : ℕ} (h : High n) (st : State n [12703,8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [12703,8191,7927,5503,127] 12704) : False := by
  exact heavy h st (by decide +kernel)

theorem r857 {n : ℕ} (h : High n) (st : State n [8191,7927,5503,991,397,199,127,43,31,25,13,11,7,3] [8191,7927,5503,397,127] 8192) : False := by
  apply step h st 307718 19 [191,1123,8747] [12703,16381,131071,262111]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r858 h child
  · subst p; exact r859 h child
  · subst p; exact r860 h child
  · subst p; exact r862 h child

theorem r856 {n : ℕ} (h : High n) (st : State n [7927,5503,991,397,199,127,43,31,25,13,11,7,3] [7927,5503,397,127] 7928) : False := by
  apply step h st 71611 17 [191] [8191,12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r857 h child
  · subst p; exact r863 h child

theorem r855 {n : ℕ} (h : High n) (st : State n [5503,991,397,199,127,43,31,25,13,11,7,3] [5503,991,397,127] 5504) : False := by
  apply step h st 40856 16 [1669] [7927,8191,12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r856 h child
  · subst p; exact r865 h child
  · subst p; exact r898 h child

theorem r854 {n : ℕ} (h : High n) (st : State n [991,397,199,127,43,31,25,13,11,7,3] [991,397,127,43] 992) : False := by
  apply step h st 25242 15 [89,163,239] [5503,7927,8191,12703]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r855 h child
  · subst p; exact r899 h child
  · subst p; exact r930 h child
  · subst p; exact r940 h child

theorem r853 {n : ℕ} (h : High n) (st : State n [397,199,127,43,31,25,13,11,7,3] [397,127,43,31] 398) : False := by
  apply step h st 8087 13 [89,239] [991,3967,5503,7873]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r854 h child
  · subst p; exact r941 h child
  · subst p; exact r956 h child
  · subst p; exact r960 h child

theorem r852 {n : ℕ} (h : High n) (st : State n [199,127,43,31,25,13,11,7,3] [199,127,43,31] 200) : False := by
  apply step h st 3001 12 [89] [397,991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r853 h child
  · subst p; exact r961 h child

theorem r851 {n : ℕ} (h : High n) (st : State n [127,43,31,25,13,11,7,3] [127,43,31,25] 128) : False := by
  apply step h st 1332 11 [47] [199,991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r852 h child
  · subst p; exact r962 h child

theorem r850 {n : ℕ} (h : High n) (st : State n [12799,61,43,31,25,13,11,7,3] [12799,61,43] 12800) : False := by
  apply step h st 19351 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r849 {n : ℕ} (h : High n) (st : State n [8599,61,43,31,25,13,11,7,3] [8599,61] 8600) : False := by
  apply step h st 16715 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r848 {n : ℕ} (h : High n) (st : State n [20983,8191,61,43,31,25,13,11,7,3] [20983,8191,25] 20984) : False := by
  apply step h st 23520 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r847 {n : ℕ} (h : High n) (st : State n [20983,16381,8191,61,43,31,25,13,11,7,3] [20983,16381,25] 20984) : False := by
  apply step h st 27463 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r846 {n : ℕ} (h : High n) (st : State n [16381,8191,61,43,31,25,13,11,7,3] [16381,61,43,25] 16382) : False := by
  apply step h st 29142 15 [] [20983]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r847 h child

theorem r845 {n : ℕ} (h : High n) (st : State n [20983,12799,8191,61,43,31,25,13,11,7,3] [20983,12799,8191] 20984) : False := by
  apply step h st 28815 15 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r844 {n : ℕ} (h : High n) (st : State n [32761,16381,12799,8191,61,43,31,25,13,11,7,3] [32761,12799,61,43] 32762) : False := by
  apply step h st 39586 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r843 {n : ℕ} (h : High n) (st : State n [32761,31231,16381,12799,8191,61,43,31,25,13,11,7,3] [32761,31231,12799,43] 32762) : False := by
  apply step h st 44261 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r842 {n : ℕ} (h : High n) (st : State n [31231,16381,12799,8191,61,43,31,25,13,11,7,3] [31231,16381,12799,43] 31232) : False := by
  apply step h st 39782 16 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r843 h child

theorem r841 {n : ℕ} (h : High n) (st : State n [32761,20983,16381,12799,8191,61,43,31,25,13,11,7,3] [32761,20983,12799] 32762) : False := by
  apply step h st 39142 16 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r840 {n : ℕ} (h : High n) (st : State n [20983,16381,12799,8191,61,43,31,25,13,11,7,3] [20983,16381,12799] 20984) : False := by
  apply step h st 34965 16 [] [32761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r841 h child

end UnitaryResearch.ComponentTable
