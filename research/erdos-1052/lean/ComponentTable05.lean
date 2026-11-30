import ComponentTable04

/-! Finite certificate for the high binary exponent case. -/
namespace UnitaryResearch.ComponentTable
open UnitaryResearch.ComponentRules
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem r711 {n : ℕ} (h : High n) (st : State n [2201599,1048573,524287,499423,131071,15607,1951,61,43,31,25,13,11,7,3] [2201599,1048573,499423,131071] 2201600) : False := by
  apply step h st 2201600 22 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r710 {n : ℕ} (h : High n) (st : State n [1048573,524287,499423,131071,15607,1951,61,43,31,25,13,11,7,3] [1048573,499423,131071,43,25] 1048574) : False := by
  apply step h st 2362913 22 [] [2201599]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r711 h child

theorem r709 {n : ℕ} (h : High n) (st : State n [524287,499423,131071,15607,1951,61,43,31,25,13,11,7,3] [524287,499423,131071,43,25] 524288) : False := by
  apply step h st 2035308 21 [1987,4289] [1048573]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r710 h child

theorem r708 {n : ℕ} (h : High n) (st : State n [499423,131071,15607,1951,61,43,31,25,13,11,7,3] [499423,131071,43,25] 499424) : False := by
  apply step h st 1365823 21 [1987,4289] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r709 h child

theorem r707 {n : ℕ} (h : High n) (st : State n [131071,15607,1951,61,43,31,25,13,11,7,3] [131071,15607,43,25] 131072) : False := by
  apply step h st 1112324 21 [1987,4289,41071] [499423,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r708 h child
  · subst p; exact r712 h child

theorem r706 {n : ℕ} (h : High n) (st : State n [51199,15607,1951,61,43,31,25,13,11,7,3] [51199,15607,43] 51200) : False := by
  exact heavy h st (by decide +kernel)

theorem r705 {n : ℕ} (h : High n) (st : State n [15607,1951,61,43,31,25,13,11,7,3] [15607,43,25] 15608) : False := by
  apply step h st 542958 20 [839,1061] [51199,131071,499423,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r706 h child
  · subst p; exact r707 h child
  · subst p; exact r714 h child
  · subst p; exact r716 h child

theorem r704 {n : ℕ} (h : High n) (st : State n [3995647,524287,12799,1951,61,43,31,25,13,11,7,3] [3995647,524287,12799,43] 3995648) : False := by
  apply step h st 5445297 23 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r703 {n : ℕ} (h : High n) (st : State n [3995647,1048573,524287,12799,1951,61,43,31,25,13,11,7,3] [3995647,1048573,12799,43] 3995648) : False := by
  apply step h st 9599539 24 [3019,92297,178481] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r702 {n : ℕ} (h : High n) (st : State n [1048573,524287,12799,1951,61,43,31,25,13,11,7,3] [1048573,12799,1951,43] 1048574) : False := by
  apply step h st 7998228 23 [3257,29749,92297] [3995647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r703 h child

theorem r701 {n : ℕ} (h : High n) (st : State n [524287,12799,1951,61,43,31,25,13,11,7,3] [524287,12799,1951,43] 524288) : False := by
  apply step h st 4889958 23 [1033,3257,29749] [1048573,3995647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r702 h child
  · subst p; exact r704 h child

theorem r700 {n : ℕ} (h : High n) (st : State n [524287,249727,12799,1951,61,43,31,25,13,11,7,3] [524287,249727,12799,43] 524288) : False := by
  exact heavy h st (by decide +kernel)

theorem r699 {n : ℕ} (h : High n) (st : State n [249727,12799,1951,61,43,31,25,13,11,7,3] [249727,12799,43] 249728) : False := by
  apply step h st 28011614 25 [487,3257,26287,29749,92297,178481,549863,926917] [524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r700 h child

theorem r698 {n : ℕ} (h : High n) (st : State n [131071,12799,1951,61,43,31,25,13,11,7,3] [131071,12799,1951,43] 131072) : False := by
  exact heavy h st (by decide +kernel)

theorem r697 {n : ℕ} (h : High n) (st : State n [15607,12799,1951,61,43,31,25,13,11,7,3] [15607,12799,43] 15608) : False := by
  exact heavy h st (by decide +kernel)

theorem r696 {n : ℕ} (h : High n) (st : State n [12799,1951,61,43,31,25,13,11,7,3] [12799,1951,43] 12800) : False := by
  apply step h st 2292864 22 [419,487,1033,1061,3257,6023,29749] [15607,131071,249727,524287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r697 h child
  · subst p; exact r698 h child
  · subst p; exact r699 h child
  · subst p; exact r701 h child

theorem r695 {n : ℕ} (h : High n) (st : State n [8599,1951,61,43,31,25,13,11,7,3] [8599,1951] 8600) : False := by
  exact heavy h st (by decide +kernel)

theorem r694 {n : ℕ} (h : High n) (st : State n [8191,1951,61,43,31,25,13,11,7,3] [8191,1951,43,25] 8192) : False := by
  exact heavy h st (by decide +kernel)

theorem r693 {n : ℕ} (h : High n) (st : State n [5503,1951,61,43,31,25,13,11,7,3] [5503,1951,25] 5504) : False := by
  exact heavy h st (by decide +kernel)

theorem r692 {n : ℕ} (h : High n) (st : State n [1951,61,43,31,25,13,11,7,3] [1951,43,25] 1952) : False := by
  apply step h st 121229 17 [83,89,419,839,1061] [5503,8191,8599,12799,15607,51199,97549]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e
  · subst p; exact r693 h child
  · subst p; exact r694 h child
  · subst p; exact r695 h child
  · subst p; exact r696 h child
  · subst p; exact r705 h child
  · subst p; exact r717 h child
  · subst p; exact r724 h child

theorem r691 {n : ℕ} (h : High n) (st : State n [487,61,43,31,25,13,11,7,3] [487,43,25] 488) : False := by
  exact heavy h st (by decide +kernel)

theorem r690 {n : ℕ} (h : High n) (st : State n [199,61,43,31,25,13,11,7,3] [199,61,43] 200) : False := by
  exact heavy h st (by decide +kernel)

theorem r689 {n : ℕ} (h : High n) (st : State n [127,61,43,31,25,13,11,7,3] [127,61,43,25] 128) : False := by
  exact heavy h st (by decide +kernel)

theorem r688 {n : ℕ} (h : High n) (st : State n [61,43,31,25,13,11,7,3] [61,43,25] 62) : False := by
  apply step h st 16810 15 [47,89,211] [127,199,487,1951,3049,5503,8191,8599,12799]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e
  · subst p; exact r689 h child
  · subst p; exact r690 h child
  · subst p; exact r691 h child
  · subst p; exact r692 h child
  · subst p; exact r725 h child
  · subst p; exact r803 h child
  · subst p; exact r832 h child
  · subst p; exact r849 h child
  · subst p; exact r850 h child

theorem r687 {n : ℕ} (h : High n) (st : State n [43,31,25,13,11,7,3] [43,31,25] 44) : False := by
  apply step h st 594 10 [] [61,127,199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r688 h child
  · subst p; exact r851 h child
  · subst p; exact r963 h child

theorem r686 {n : ℕ} (h : High n) (st : State n [31,25,13,11,7,3] [31,25,11] 32) : False := by
  apply step h st 252 8 [] [43,61,127,199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e
  · subst p; exact r687 h child
  · subst p; exact r966 h child
  · subst p; exact r977 h child
  · subst p; exact r980 h child

theorem r685 {n : ℕ} (h : High n) (st : State n [25,13,11,7,3] [25,11] 26) : False := by
  apply step h st 113 7 [] [31,43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r686 h child
  · subst p; exact r981 h child

theorem r684 {n : ℕ} (h : High n) (st : State n [13,11,7,3] [13,11] 14) : False := by
  apply step h st 73 7 [] [25,31,43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r685 h child
  · subst p; exact r984 h child
  · subst p; exact r1000 h child

theorem r683 {n : ℕ} (h : High n) (st : State n [11,7,3] [11,7] 12) : False := by
  apply step h st 44 6 [] [13,31,43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r684 h child
  · subst p; exact r1001 h child
  · subst p; exact r1005 h child

theorem r682 {n : ℕ} (h : High n) (st : State n [7,3] [7,3] 8) : False := by
  apply step h st 30 5 [] [11,13,23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e
  · subst p; exact r683 h child
  · subst p; exact r1006 h child
  · subst p; exact r1028 h child

theorem r681 {n : ℕ} (h : High n) (st : State n [73,61,37,31,19,5,3] [73,61] 74) : False := by
  apply step h st 97 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r680 {n : ℕ} (h : High n) (st : State n [61,37,31,19,5,3] [61,37] 62) : False := by
  apply step h st 83 7 [] [73]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r681 h child

theorem r679 {n : ℕ} (h : High n) (st : State n [37,31,19,5,3] [37,31] 38) : False := by
  apply step h st 72 7 [] [61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r680 h child

theorem r678 {n : ℕ} (h : High n) (st : State n [31,19,5,3] [31,19] 32) : False := by
  apply step h st 58 6 [] [37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r679 h child

theorem r677 {n : ℕ} (h : High n) (st : State n [19,5,3] [19] 20) : False := by
  apply step h st 36 6 [] [31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r678 h child

theorem r676 {n : ℕ} (h : High n) (st : State n [79,7,5,3] [79,7] 80) : False := by
  apply step h st 105 7 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r675 {n : ℕ} (h : High n) (st : State n [139,31,7,5,3] [139,31] 140) : False := by
  apply step h st 159 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r674 {n : ℕ} (h : High n) (st : State n [223,127,31,7,5,3] [223,127,31,5] 224) : False := by
  apply step h st 264 9 [19,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r673 {n : ℕ} (h : High n) (st : State n [139,127,31,7,5,3] [139,127,31] 140) : False := by
  apply step h st 234 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r672 {n : ℕ} (h : High n) (st : State n [127,31,7,5,3] [127,31,7,5] 128) : False := by
  apply step h st 241 8 [] [139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r673 h child
  · subst p; exact r674 h child

theorem r671 {n : ℕ} (h : High n) (st : State n [223,157,79,31,7,5,3] [223,157,31] 224) : False := by
  apply step h st 291 9 [19] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r670 {n : ℕ} (h : High n) (st : State n [157,79,31,7,5,3] [157,31,7] 158) : False := by
  apply step h st 258 9 [19] [223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r671 h child

theorem r669 {n : ℕ} (h : High n) (st : State n [223,127,79,31,7,5,3] [223,127,79,31] 224) : False := by
  apply step h st 365 9 [19,23] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r668 {n : ℕ} (h : High n) (st : State n [313,157,127,79,31,7,5,3] [313,127,31,7] 314) : False := by
  apply step h st 431 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r667 {n : ℕ} (h : High n) (st : State n [313,223,157,127,79,31,7,5,3] [313,223,127,31] 314) : False := by
  apply step h st 513 10 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r666 {n : ℕ} (h : High n) (st : State n [223,157,127,79,31,7,5,3] [223,157,127,31] 224) : False := by
  apply step h st 452 9 [19,23] [313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r667 h child

theorem r665 {n : ℕ} (h : High n) (st : State n [157,127,79,31,7,5,3] [157,127,31,7] 158) : False := by
  apply step h st 387 9 [19,23] [223,313]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r666 h child
  · subst p; exact r668 h child

theorem r664 {n : ℕ} (h : High n) (st : State n [127,79,31,7,5,3] [127,79,31,7] 128) : False := by
  apply step h st 321 9 [19,23] [157,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r665 h child
  · subst p; exact r669 h child

theorem r663 {n : ℕ} (h : High n) (st : State n [79,31,7,5,3] [79,31,7] 80) : False := by
  apply step h st 222 8 [] [127,157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r664 h child
  · subst p; exact r670 h child

theorem r662 {n : ℕ} (h : High n) (st : State n [223,61,31,7,5,3] [223,61,5] 224) : False := by
  apply step h st 270 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r661 {n : ℕ} (h : High n) (st : State n [139,61,31,7,5,3] [139,61] 140) : False := by
  apply step h st 233 8 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r660 {n : ℕ} (h : High n) (st : State n [223,127,61,31,7,5,3] [223,127,61,5] 224) : False := by
  apply step h st 411 9 [23,29] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r659 {n : ℕ} (h : High n) (st : State n [277,139,127,61,31,7,5,3] [277,127,61] 278) : False := by
  apply step h st 436 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r658 {n : ℕ} (h : High n) (st : State n [139,127,61,31,7,5,3] [139,127,61] 140) : False := by
  apply step h st 377 9 [23] [277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r659 h child

theorem r657 {n : ℕ} (h : High n) (st : State n [127,61,31,7,5,3] [127,61,7,5] 128) : False := by
  apply step h st 356 9 [23,29] [139,223]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r658 h child
  · subst p; exact r660 h child

theorem r656 {n : ℕ} (h : High n) (st : State n [241,121,61,31,7,5,3] [241,7,5] 242) : False := by
  apply step h st 343 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r655 {n : ℕ} (h : High n) (st : State n [241,223,121,61,31,7,5,3] [241,223,5] 242) : False := by
  apply step h st 405 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r654 {n : ℕ} (h : High n) (st : State n [223,121,61,31,7,5,3] [223,121,5] 224) : False := by
  apply step h st 347 9 [] [241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r655 h child

theorem r653 {n : ℕ} (h : High n) (st : State n [277,139,121,61,31,7,5,3] [277,121] 278) : False := by
  apply step h st 355 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r652 {n : ℕ} (h : High n) (st : State n [277,241,139,121,61,31,7,5,3] [277,241] 278) : False := by
  apply step h st 434 9 [] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r651 {n : ℕ} (h : High n) (st : State n [241,139,121,61,31,7,5,3] [241,139] 242) : False := by
  apply step h st 364 9 [] [277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  subst p; exact r652 h child

theorem r650 {n : ℕ} (h : High n) (st : State n [139,121,61,31,7,5,3] [139,121] 140) : False := by
  apply step h st 306 9 [] [241,277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e
  · subst p; exact r651 h child
  · subst p; exact r653 h child

theorem r649 {n : ℕ} (h : High n) (st : State n [241,127,121,61,31,7,5,3] [241,127,7,5] 242) : False := by
  apply step h st 562 10 [37,43] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

theorem r648 {n : ℕ} (h : High n) (st : State n [241,223,127,121,61,31,7,5,3] [241,223,127,5] 242) : False := by
  apply step h st 710 10 [37] []
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro p hp child
  simp at hp

end UnitaryResearch.ComponentTable
