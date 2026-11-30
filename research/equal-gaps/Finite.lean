import OMAReductions.R_oeis_a070931_R1
import Mathlib.Tactic

open OMA.S_oeis_a070931

private lemma cubeGap (k x v : ℕ) (h : x^3 = k^2+v)
    (hl : x = 0 ∨ (x-1)^3 < k^2) : minCube k = v := by
  let s := {r : ℕ | ∃ z : ℤ, z^3-(k:ℤ)^2 = r}
  have hv : v ∈ s := by
    refine ⟨x,?_⟩
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (by omega : x^3=v+k^2)
  change sInf s = v
  apply le_antisymm (csInf_le' hv) (le_csInf ⟨_,hv⟩ ?_)
  rintro b ⟨z,hz⟩
  have hz0 : 0 ≤ z := by by_contra! hn; nlinarith [sq_nonneg z,mul_neg_of_neg_of_pos hn (sq_pos_of_neg hn)]
  lift z to ℕ using hz0 with w
  have hw : w^3=k^2+b := by exact_mod_cast (show (w:ℤ)^3 = (k:ℤ)^2+b by linarith)
  have hx : x ≤ w := by
    rcases hl with rfl|hl
    · omega
    by_contra! hn
    have := Nat.pow_le_pow_left (by omega : w ≤ x-1) 3
    omega
  have := Nat.pow_le_pow_left hx 3
  omega

private lemma squareGap (k x v : ℕ) (h : x^2=k^3+v)
    (hl : x = 0 ∨ (x-1)^2 < k^3) : minSquare k = v := by
  let s := {r : ℕ | ∃ z : ℤ, z^2-(k:ℤ)^3 = r}
  have hv : v ∈ s := by
    refine ⟨x,sub_eq_iff_eq_add.mpr ?_⟩
    exact_mod_cast (by omega : x^2=v+k^3)
  change sInf s = v
  apply le_antisymm (csInf_le' hv) (le_csInf ⟨_,hv⟩ ?_)
  rintro b ⟨z,hz⟩
  have hw : z.natAbs^2=k^3+b := by
    have e : z^2 = (((k^3+b : ℕ) : ℤ)) := by push_cast; linarith
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs e
  have hx : x ≤ z.natAbs := by
    rcases hl with rfl|hl
    · omega
    by_contra! hn
    have := Nat.pow_le_pow_left (by omega : z.natAbs ≤ x-1) 2
    omega
  have := Nat.pow_le_pow_left hx 2
  omega

theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  let c : List ℕ := [0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25]
  let t : List ℕ := [0, 1, 3, 6, 8, 12, 15, 19, 23, 27, 32, 37, 42, 47, 53, 59, 64, 71, 77, 83, 90, 97, 104, 111, 118, 125, 133, 141, 149, 157, 165, 173, 182, 190, 199, 208, 216, 226, 235, 244, 253, 263, 273, 282, 292, 302, 312, 323, 333, 343, 354, 365, 375, 386, 397, 408, 420, 431, 442, 454, 465, 477, 489, 501, 512, 525, 537, 549, 561, 574, 586, 599, 611, 624, 637, 650, 663, 676, 689, 703, 716, 729, 743, 757, 770, 784, 798, 812, 826, 840, 854, 869, 883, 897, 912, 926, 941, 956, 971, 986, 1000, 1016, 1031, 1046, 1061, 1076, 1092, 1107, 1123, 1138, 1154, 1170, 1186, 1202, 1218, 1234, 1250, 1266, 1282, 1299, 1315]
  have cert : ∀ i : Fin 121, let k := i.val; let x := (c.getD k 0); let y := (t.getD k 0);
      k^2 ≤ x^3 ∧ (x = 0 ∨ (x-1)^3 < k^2) ∧
      k^3 ≤ y^2 ∧ (y = 0 ∨ (y-1)^2 < k^3) ∧
      ((1 ≤ k ∧ x^3-k^2 = y^2-k^3) ↔ k=1 ∨ k=64 ∨ k=68 ∨ k=120) := by
    dsimp only [c,t]
    decide +kernel
  intro k hk
  obtain ⟨hc,hc',ht,ht',he⟩ := cert ⟨k,hk⟩
  change k^2 ≤ (c.getD k 0)^3 at hc
  change k^3 ≤ (t.getD k 0)^2 at ht
  unfold P
  rw [cubeGap k (c.getD k 0) ((c.getD k 0)^3-k^2) (by omega) hc',
      squareGap k (t.getD k 0) ((t.getD k 0)^2-k^3) (by omega) ht']
  exact he
