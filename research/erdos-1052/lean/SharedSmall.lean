import SharedSmallTools

/-! Low binary exponents under the bound on shared reciprocal mass. -/
namespace UnitaryResearch.SharedSmall
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SharedSmallTools
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem a1 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=1) : n=6 := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : 3∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m3⟩,e3⟩
  have sub : ({3} : Finset ℕ)⊆PrimeForest.simple n := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact s3
  exact (SmallBinary.exact_number_of_perfect hn e2 {3} sub (by decide +kernel)).trans (by decide +kernel)

theorem a2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=2) : n=60 := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=1) hn small m5 e5
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : 3∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m3⟩,e3⟩
  have s5 : 5∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m5⟩,e5⟩
  have sub : ({3,5} : Finset ℕ)⊆PrimeForest.simple n := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨s3,s5⟩
  exact (SmallBinary.exact_number_of_perfect hn e2 {3,5} sub (by decide +kernel)).trans (by decide +kernel)

theorem a3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=3) : False := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=4) : False := by
  have m2 := two hn
  obtain ⟨m17, e17⟩ := force (r:=17) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m17 e17
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m17 e17 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=5) : False := by
  have m2 := two hn
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a6 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=6) : n=87360 := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m13, e13⟩ := force (r:=13) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=1) hn small m5 e5
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m7, e7⟩ := force (r:=7) (f:=1) hn small m13 e13
    (by norm_num : Nat.Prime 7) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : 3∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m3⟩,e3⟩
  have s5 : 5∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m5⟩,e5⟩
  have s7 : 7∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m7⟩,e7⟩
  have s13 : 13∈PrimeForest.simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,m13⟩,e13⟩
  have sub : ({3,5,7,13} : Finset ℕ)⊆PrimeForest.simple n := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨s3,s5,s7,s13⟩
  exact (SmallBinary.exact_number_of_perfect hn e2 {3,5,7,13} sub (by decide +kernel)).trans (by decide +kernel)

theorem a7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=7) : False := by
  have m2 := two hn
  obtain ⟨m43, e43⟩ := force (r:=43) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m43 e43
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=8) : False := by
  have m2 := two hn
  obtain ⟨m257, e257⟩ := force (r:=257) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 257) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m43, e43⟩ := force (r:=43) (f:=1) hn small m257 e257
    (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m43 e43
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m257 e257 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=9) : False := by
  have m2 := two hn
  obtain ⟨m19, e19⟩ := force (r:=19) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 19) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m19 e19
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=10) : False := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=2) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m41, e41⟩ := force (r:=41) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 41) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m13, e13⟩ := force (r:=13) (f:=1) hn small m5 e5
    (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m41 e41 m13 e13 (by norm_num : Nat.Prime 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=11) : False := by
  have m2 := two hn
  obtain ⟨m683, e683⟩ := force (r:=683) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 683) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m683 e683 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=12) : False := by
  have m2 := two hn
  obtain ⟨m17, e17⟩ := force (r:=17) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m17 e17
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m17 e17 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=13) : False := by
  have m2 := two hn
  obtain ⟨m2731, e2731⟩ := force (r:=2731) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 2731) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m683, e683⟩ := force (r:=683) (f:=1) hn small m2731 e2731
    (by norm_num : Nat.Prime 683) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m683 e683 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=14) : False := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m29, e29⟩ := force (r:=29) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 29) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m5 e5 m29 e29 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=15) : False := by
  have m2 := two hn
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=16) : False := by
  have m2 := two hn
  obtain ⟨m65537, e65537⟩ := force (r:=65537) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 65537) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m65537 e65537
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m65537 e65537 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=17) : False := by
  have m2 := two hn
  obtain ⟨m43691, e43691⟩ := force (r:=43691) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 43691) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m43691 e43691 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a18 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=18) : False := by
  have m2 := two hn
  obtain ⟨m109, e109⟩ := force (r:=109) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 109) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m109 e109 (by norm_num : Nat.Prime 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=19) : False := by
  have m2 := two hn
  obtain ⟨m174763, e174763⟩ := force (r:=174763) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 174763) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m43691, e43691⟩ := force (r:=43691) (f:=1) hn small m174763 e174763
    (by norm_num : Nat.Prime 43691) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m43691 e43691 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a20 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=20) : False := by
  have m2 := two hn
  obtain ⟨m17, e17⟩ := force (r:=17) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m17 e17
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m17 e17 m5 e5 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a21 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=21) : False := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=2) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5419, e5419⟩ := force (r:=5419) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5419) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m3 e3 m5419 e5419 (by norm_num : Nat.Prime 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a22 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=22) : False := by
  have m2 := two hn
  obtain ⟨m397, e397⟩ := force (r:=397) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 397) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m199, e199⟩ := force (r:=199) (f:=1) hn small m397 e397
    (by norm_num : Nat.Prime 199) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m199 e199 (by norm_num : Nat.Prime 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=23) : False := by
  have m2 := two hn
  obtain ⟨m2796203, e2796203⟩ := force (r:=2796203) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 2796203) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m2796203 e2796203 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a24 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=24) : False := by
  have m2 := two hn
  obtain ⟨m97, e97⟩ := force (r:=97) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 97) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m673, e673⟩ := force (r:=673) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 673) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m7, e7⟩ := force (r:=7) (f:=2) hn small m97 e97
    (by norm_num : Nat.Prime 7) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m337, e337⟩ := force (r:=337) (f:=1) hn small m673 e673
    (by norm_num : Nat.Prime 337) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=2) hn small m7 e7
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m337 e337 m5 e5 (by norm_num : Nat.Prime 13)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=25) : False := by
  have m2 := two hn
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a26 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=26) : False := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m53, e53⟩ := force (r:=53) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 53) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m5 e5 m53 e53 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a27 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=27) : False := by
  have m2 := two hn
  obtain ⟨m3, e3⟩ := force (r:=3) (f:=4) hn small m2 e2
    (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m41, e41⟩ := force (r:=41) (f:=1) hn small m3 e3
    (by norm_num : Nat.Prime 41) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m41 e41 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a28 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=28) : False := by
  have m2 := two hn
  obtain ⟨m17, e17⟩ := force (r:=17) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m15790321, e15790321⟩ := force (r:=15790321) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 15790321) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m1361, e1361⟩ := force (r:=1361) (f:=1) hn small m15790321 e15790321
    (by norm_num : Nat.Prime 1361) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m17 e17 m1361 e1361 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=29) : False := by
  have m2 := two hn
  obtain ⟨m59, e59⟩ := force (r:=59) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 59) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m59 e59 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a30 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=30) : False := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=2) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m5 e5 (by norm_num : Nat.Prime 13)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=31) : False := by
  have m2 := two hn
  obtain ⟨m715827883, e715827883⟩ := force (r:=715827883) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 715827883) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m59, e59⟩ := force (r:=59) (f:=1) hn small m715827883 e715827883
    (by norm_num : Nat.Prime 59) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m59 e59 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=32) : False := by
  have m2 := two hn
  obtain ⟨m641, e641⟩ := force (r:=641) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 641) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m107, e107⟩ := force (r:=107) (f:=1) hn small m641 e641
    (by norm_num : Nat.Prime 107) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m641 e641 m107 e107 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a33 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=33) : False := by
  have m2 := two hn
  obtain ⟨m683, e683⟩ := force (r:=683) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 683) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m683 e683 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a34 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=34) : False := by
  have m2 := two hn
  obtain ⟨m5, e5⟩ := force (r:=5) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨m137, e137⟩ := force (r:=137) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 137) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m5 e5 m137 e137 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a35 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : SharedProjection.Thin n) (e2 : n.factorization 2=35) : False := by
  have m2 := two hn
  obtain ⟨m11, e11⟩ := force (r:=11) (f:=1) hn small m2 e2
    (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact collision hn small m2 e2 m11 e11 (by norm_num : Nat.Prime 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end UnitaryResearch.SharedSmall
