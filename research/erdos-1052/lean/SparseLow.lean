import SmallBinary
import OddHarmonic

/-! Explicit paths from each binary numerator to a repeated request for a
simple prime, or to a complete unitary perfect number. -/
namespace UnitaryResearch.SmallTable
open Finset UnitaryResearch.SmallBinary UnitaryResearch.SparseState UnitaryResearch.PrimeForest
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem a1 {n : ℕ} (h : Thin n) (ha : n.factorization 2=1) : n=6 ∨ n=60 ∨ n=87360 := by
  have m3 : 3∈simple n := seed h ha (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({3} : Finset ℕ)⊆simple n := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p; assumption
  have eq := exact_number h ha {3} sub (by decide +kernel)
  exact (Or.inl) (eq.trans (by decide +kernel))

theorem a2 {n : ℕ} (h : Thin n) (ha : n.factorization 2=2) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({3,5} : Finset ℕ)⊆simple n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with e | e <;> subst p <;> assumption
  have eq := exact_number h ha {3,5} sub (by decide +kernel)
  exact (Or.inr ∘ Or.inl) (eq.trans (by decide +kernel))

theorem a3 {n : ℕ} (h : Thin n) (ha : n.factorization 2=3) : n=6 ∨ n=60 ∨ n=87360 := by
  have m3 : 3∈simple n := seed h ha (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (two_base h)
  rw [ha]; decide +kernel

theorem a4 {n : ℕ} (h : Thin n) (ha : n.factorization 2=4) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a5 {n : ℕ} (h : Thin n) (ha : n.factorization 2=5) : n=6 ∨ n=60 ∨ n=87360 := by
  have m3 : 3∈simple n := seed h ha (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have m11 : 11∈simple n := seed h ha (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (two_base h) (base_at m11) (by decide)
  · rw [ha]; decide +kernel
  · rw [norm_at m11]; decide +kernel

theorem a6 {n : ℕ} (h : Thin n) (ha : n.factorization 2=6) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m13 : 13∈simple n := seed h ha (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have m7 : 7∈simple n := follows h m13 (by norm_num : Nat.Prime 7) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({3,5,7,13} : Finset ℕ)⊆simple n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with e | e | e | e <;> subst p <;> assumption
  have eq := exact_number h ha {3,5,7,13} sub (by decide +kernel)
  exact (Or.inr ∘ Or.inr) (eq.trans (by decide +kernel))

theorem a7 {n : ℕ} (h : Thin n) (ha : n.factorization 2=7) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤7)) (ha ▸ (by decide : Odd 7))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a8 {n : ℕ} (h : Thin n) (ha : n.factorization 2=8) : n=6 ∨ n=60 ∨ n=87360 := by
  have m257 : 257∈simple n := seed h ha (by norm_num : Nat.Prime 257) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m257 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have m43 : 43∈simple n := follows h m257 (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (by decide +kernel)
  have m11 : 11∈simple n := follows h m43 (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m257) (base_at m11) (by decide)
  · rw [norm_at m257]; decide +kernel
  · rw [norm_at m11]; decide +kernel

theorem a9 {n : ℕ} (h : Thin n) (ha : n.factorization 2=9) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤9)) (ha ▸ (by decide : Odd 9))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a10 {n : ℕ} (h : Thin n) (ha : n.factorization 2=10) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m5 (two_base h)
  rw [ha]; decide +kernel

theorem a11 {n : ℕ} (h : Thin n) (ha : n.factorization 2=11) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤11)) (ha ▸ (by decide : Odd 11))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a12 {n : ℕ} (h : Thin n) (ha : n.factorization 2=12) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a13 {n : ℕ} (h : Thin n) (ha : n.factorization 2=13) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤13)) (ha ▸ (by decide : Odd 13))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a14 {n : ℕ} (h : Thin n) (ha : n.factorization 2=14) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m29 : 29∈simple n := seed h ha (by norm_num : Nat.Prime 29) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m5) (base_at m29) (by decide)
  · rw [norm_at m5]; decide +kernel
  · rw [norm_at m29]; decide +kernel

theorem a15 {n : ℕ} (h : Thin n) (ha : n.factorization 2=15) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤15)) (ha ▸ (by decide : Odd 15))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a16 {n : ℕ} (h : Thin n) (ha : n.factorization 2=16) : n=6 ∨ n=60 ∨ n=87360 := by
  have m65537 : 65537∈simple n := seed h ha (by norm_num : Nat.Prime 65537) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m65537 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m65537)
  rw [norm_at m65537]; decide +kernel

theorem a17 {n : ℕ} (h : Thin n) (ha : n.factorization 2=17) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤17)) (ha ▸ (by decide : Odd 17))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a18 {n : ℕ} (h : Thin n) (ha : n.factorization 2=18) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m109 : 109∈simple n := seed h ha (by norm_num : Nat.Prime 109) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m5 (two_base h) (base_at m109) (by decide)
  · rw [ha]; decide +kernel
  · rw [norm_at m109]; decide +kernel

theorem a19 {n : ℕ} (h : Thin n) (ha : n.factorization 2=19) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤19)) (ha ▸ (by decide : Odd 19))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a20 {n : ℕ} (h : Thin n) (ha : n.factorization 2=20) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a21 {n : ℕ} (h : Thin n) (ha : n.factorization 2=21) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤21)) (ha ▸ (by decide : Odd 21))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a22 {n : ℕ} (h : Thin n) (ha : n.factorization 2=22) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m397 : 397∈simple n := seed h ha (by norm_num : Nat.Prime 397) (by decide) (by decide +kernel) (by decide +kernel)
  have m199 : 199∈simple n := follows h m397 (by norm_num : Nat.Prime 199) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m5 (base_at m199)
  rw [norm_at m199]; decide +kernel

theorem a23 {n : ℕ} (h : Thin n) (ha : n.factorization 2=23) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤23)) (ha ▸ (by decide : Odd 23))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a24 {n : ℕ} (h : Thin n) (ha : n.factorization 2=24) : n=6 ∨ n=60 ∨ n=87360 := by
  have m97 : 97∈simple n := seed h ha (by norm_num : Nat.Prime 97) (by decide) (by decide +kernel) (by decide +kernel)
  have m7 : 7∈simple n := follows h m97 (by norm_num : Nat.Prime 7) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m7 (base_at m97)
  rw [norm_at m97]; decide +kernel

theorem a25 {n : ℕ} (h : Thin n) (ha : n.factorization 2=25) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤25)) (ha ▸ (by decide : Odd 25))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a26 {n : ℕ} (h : Thin n) (ha : n.factorization 2=26) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m53 : 53∈simple n := seed h ha (by norm_num : Nat.Prime 53) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m53)
  rw [norm_at m53]; decide +kernel

theorem a27 {n : ℕ} (h : Thin n) (ha : n.factorization 2=27) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤27)) (ha ▸ (by decide : Odd 27))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a28 {n : ℕ} (h : Thin n) (ha : n.factorization 2=28) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a29 {n : ℕ} (h : Thin n) (ha : n.factorization 2=29) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤29)) (ha ▸ (by decide : Odd 29))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a30 {n : ℕ} (h : Thin n) (ha : n.factorization 2=30) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m5 (two_base h)
  rw [ha]; decide +kernel

theorem a31 {n : ℕ} (h : Thin n) (ha : n.factorization 2=31) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤31)) (ha ▸ (by decide : Odd 31))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a32 {n : ℕ} (h : Thin n) (ha : n.factorization 2=32) : n=6 ∨ n=60 ∨ n=87360 := by
  have m641 : 641∈simple n := seed h ha (by norm_num : Nat.Prime 641) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m641 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have m107 : 107∈simple n := follows h m641 (by norm_num : Nat.Prime 107) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m107)
  rw [norm_at m107]; decide +kernel

theorem a33 {n : ℕ} (h : Thin n) (ha : n.factorization 2=33) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤33)) (ha ▸ (by decide : Odd 33))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a34 {n : ℕ} (h : Thin n) (ha : n.factorization 2=34) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m137 : 137∈simple n := seed h ha (by norm_num : Nat.Prime 137) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m5) (base_at m137) (by decide)
  · rw [norm_at m5]; decide +kernel
  · rw [norm_at m137]; decide +kernel

theorem a35 {n : ℕ} (h : Thin n) (ha : n.factorization 2=35) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤35)) (ha ▸ (by decide : Odd 35))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a36 {n : ℕ} (h : Thin n) (ha : n.factorization 2=36) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a37 {n : ℕ} (h : Thin n) (ha : n.factorization 2=37) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤37)) (ha ▸ (by decide : Odd 37))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a38 {n : ℕ} (h : Thin n) (ha : n.factorization 2=38) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m229 : 229∈simple n := seed h ha (by norm_num : Nat.Prime 229) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m5 (two_base h) (base_at m229) (by decide)
  · rw [ha]; decide +kernel
  · rw [norm_at m229]; decide +kernel

theorem a39 {n : ℕ} (h : Thin n) (ha : n.factorization 2=39) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤39)) (ha ▸ (by decide : Odd 39))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a40 {n : ℕ} (h : Thin n) (ha : n.factorization 2=40) : n=6 ∨ n=60 ∨ n=87360 := by
  have m257 : 257∈simple n := seed h ha (by norm_num : Nat.Prime 257) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m257 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  have m43 : 43∈simple n := follows h m257 (by norm_num : Nat.Prime 43) (by decide) (by decide +kernel) (by decide +kernel)
  have m11 : 11∈simple n := follows h m43 (by norm_num : Nat.Prime 11) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m257) (base_at m11) (by decide)
  · rw [norm_at m257]; decide +kernel
  · rw [norm_at m11]; decide +kernel

theorem a41 {n : ℕ} (h : Thin n) (ha : n.factorization 2=41) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤41)) (ha ▸ (by decide : Odd 41))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a42 {n : ℕ} (h : Thin n) (ha : n.factorization 2=42) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m29 : 29∈simple n := seed h ha (by norm_num : Nat.Prime 29) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m5) (base_at m29) (by decide)
  · rw [norm_at m5]; decide +kernel
  · rw [norm_at m29]; decide +kernel

theorem a43 {n : ℕ} (h : Thin n) (ha : n.factorization 2=43) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤43)) (ha ▸ (by decide : Odd 43))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a44 {n : ℕ} (h : Thin n) (ha : n.factorization 2=44) : n=6 ∨ n=60 ∨ n=87360 := by
  have m17 : 17∈simple n := seed h ha (by norm_num : Nat.Prime 17) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m17 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m17)
  rw [norm_at m17]; decide +kernel

theorem a45 {n : ℕ} (h : Thin n) (ha : n.factorization 2=45) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤45)) (ha ▸ (by decide : Odd 45))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a46 {n : ℕ} (h : Thin n) (ha : n.factorization 2=46) : n=6 ∨ n=60 ∨ n=87360 := by
  have m5 : 5∈simple n := seed h ha (by norm_num : Nat.Prime 5) (by decide) (by decide +kernel) (by decide +kernel)
  have m1013 : 1013∈simple n := seed h ha (by norm_num : Nat.Prime 1013) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m5 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply reused h m3 (base_at m5) (base_at m1013) (by decide)
  · rw [norm_at m5]; decide +kernel
  · rw [norm_at m1013]; decide +kernel

theorem a47 {n : ℕ} (h : Thin n) (ha : n.factorization 2=47) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤47)) (ha ▸ (by decide : Odd 47))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem a48 {n : ℕ} (h : Thin n) (ha : n.factorization 2=48) : n=6 ∨ n=60 ∨ n=87360 := by
  have m65537 : 65537∈simple n := seed h ha (by norm_num : Nat.Prime 65537) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 : 3∈simple n := follows h m65537 (by norm_num : Nat.Prime 3) (by decide) (by decide +kernel) (by decide +kernel)
  exfalso
  apply double h m3 (base_at m65537)
  rw [norm_at m65537]; decide +kernel

theorem a49 {n : ℕ} (h : Thin n) (ha : n.factorization 2=49) : n=6 ∨ n=60 ∨ n=87360 := by
  exfalso
  have bad := UnitaryResearch.OddHarmonic.odd_binary_reciprocal_sum h.1 (ha ▸ (by decide : 7≤49)) (ha ▸ (by decide : Odd 49))
  exact (not_lt_of_ge (h.2.trans (by norm_num [sigma]))) bad

theorem below_fifty {n : ℕ} (h : Thin n) (a : ℕ) (ha : n.factorization 2=a) (lo : 0<a) (hi : a<50) : n=6 ∨ n=60 ∨ n=87360 := by
  interval_cases a
  · exact a1 h ha
  · exact a2 h ha
  · exact a3 h ha
  · exact a4 h ha
  · exact a5 h ha
  · exact a6 h ha
  · exact a7 h ha
  · exact a8 h ha
  · exact a9 h ha
  · exact a10 h ha
  · exact a11 h ha
  · exact a12 h ha
  · exact a13 h ha
  · exact a14 h ha
  · exact a15 h ha
  · exact a16 h ha
  · exact a17 h ha
  · exact a18 h ha
  · exact a19 h ha
  · exact a20 h ha
  · exact a21 h ha
  · exact a22 h ha
  · exact a23 h ha
  · exact a24 h ha
  · exact a25 h ha
  · exact a26 h ha
  · exact a27 h ha
  · exact a28 h ha
  · exact a29 h ha
  · exact a30 h ha
  · exact a31 h ha
  · exact a32 h ha
  · exact a33 h ha
  · exact a34 h ha
  · exact a35 h ha
  · exact a36 h ha
  · exact a37 h ha
  · exact a38 h ha
  · exact a39 h ha
  · exact a40 h ha
  · exact a41 h ha
  · exact a42 h ha
  · exact a43 h ha
  · exact a44 h ha
  · exact a45 h ha
  · exact a46 h ha
  · exact a47 h ha
  · exact a48 h ha
  · exact a49 h ha

#print axioms below_fifty
end UnitaryResearch.SmallTable
