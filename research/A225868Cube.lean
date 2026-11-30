import OMAReductions.R_oeis_a225868_R1
import Mathlib.Tactic

namespace A225868
open OMA.S_oeis_a225868

private theorem three_cap (m : ℕ) (hm : InSeq m) (hp : m.Prime) (hm6 : 6 ≤ m)
    (a b c d : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (da : a ∣ m+2) (db : b ∣ m+2) (dc : c ∣ m+2) (dd : d ∣ m+2) : False := by
  have ho := hp.odd_of_ne_two (by omega)
  have mem (x : ℕ) (hx : 1<x) (dx : x ∣ m+2) :
      x ∈ (m+2).divisors.filter (fun d => 1 < d ∧ 2 ∣ m+d) := by
    have hx' : ¬ 2 ∣ x := by
      intro h; have := h.trans dx; rcases ho with ⟨s,hs⟩; omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dx, by omega⟩, hx, by rcases ho with ⟨s,hs⟩; omega⟩
  have hsub : ({a,b,c,d} : Finset ℕ) ⊆ (m+2).divisors.filter (fun x => 1 < x ∧ 2 ∣ m+x) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem _ ha da
    · exact mem _ hb db
    · exact mem _ hc dc
    · exact mem _ hd dd
  have hh := Finset.card_le_card hsub
  have hs : ({a,b,c,d} : Finset ℕ).card = 4 := by simp [hab,hac,had,hbc,hbd,hcd]
  rw [hs] at hh
  change 4 ≤ cnt m 2 at hh
  have hk : 2 ∈ Finset.Icc 2 ((m-2)/2) := by simp; omega
  have hf : cnt m 2 ≤ f m := Finset.le_sup (f := cnt m) hk
  change f m = 3 at hm
  omega

private theorem no_mixed_triple {m a b c : ℕ} (hm : InSeq m) (hp : m.Prime) (hm6 : 6 ≤ m)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hab : a ≠ b) (he : m+2 = a*b*c) : False := by
  have h1 : a < a*b := by nlinarith
  have h2 : b < a*b := by nlinarith
  have h3 : a*b < a*b*c := by nlinarith [Nat.mul_pos (by omega : 0<a) (by omega : 0<b),Nat.mul_le_mul_right (a*b) hc]
  apply three_cap m hm hp hm6 a b (a*b) (a*b*c) ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [he]; exact ⟨b*c, by ring⟩
  · rw [he]; exact ⟨a*c, by ring⟩
  · rw [he]; exact ⟨c, rfl⟩
  · rw [he]

/-- At two, four prime factors or three nonidentical prime factors give four divisors. -/
theorem cube_alternative (m : ℕ) (hm : InSeq m) (hp : m.Prime) :
    (m+2).Prime ∨ (m+2).primeFactorsList.length = 2 ∨ ∃ q : ℕ, q.Prime ∧ m+2=q^3 := by
  by_cases hm6 : 6 ≤ m
  swap
  · have : m ≤ 5 := by omega
    interval_cases m <;> first | (left; decide) | (exfalso; exact (by decide : ¬ Nat.Prime 4) hp) | (right; left; change (2^2 : ℕ).primeFactorsList.length = 2; simp)
  have he := Nat.prod_primeFactorsList (n:=m+2) (by omega)
  have hall (a : ℕ) (ha : a ∈ (m+2).primeFactorsList) := Nat.prime_of_mem_primeFactorsList ha
  cases h : (m+2).primeFactorsList with
  | nil => simp [h] at he
  | cons a tail =>
    have pa := hall a (by simp [h])
    cases tail with
    | nil => simp [h] at he; exact Or.inl (he ▸ pa)
    | cons b tail =>
      have pb := hall b (by simp [h]); have ha := pa.one_lt; have hb := pb.one_lt
      cases tail with
      | nil => exact Or.inr (Or.inl (by simp))
      | cons c tail =>
        have pc := hall c (by simp [h]); have hc := pc.one_lt
        cases tail with
        | nil =>
          simp [h] at he
          by_cases hab : a = b
          · subst b
            by_cases hac : a = c
            · subst c; exact Or.inr (Or.inr ⟨a,pa,by rw [← he]; ring⟩)
            · exfalso; exact no_mixed_triple hm hp hm6 ha hc ha hac (by rw [← he]; ring)
          · exfalso; exact no_mixed_triple hm hp hm6 ha hb hc hab (by rw [← he]; ring)
        | cons d tail =>
          have pd := hall d (by simp [h]); have hd := pd.one_lt
          have hpos : 0 < tail.prod := by
            apply List.prod_pos; intro x hx
            exact (hall x (by simp [h,hx])).pos
          simp [h] at he
          have h1 : a < a*b := by nlinarith
          have h2 : a*b < a*b*c := by nlinarith [Nat.mul_pos (by omega : 0<a) (by omega : 0<b),Nat.mul_le_mul_right (a*b) hc]
          have h3 : a*b*c < m+2 := by
            have hx : 1 < d*tail.prod := by nlinarith
            have H := Nat.mul_lt_mul_of_pos_left hx (by positivity : 0<a*b*c)
            nlinarith
          exfalso
          apply three_cap m hm hp hm6 a (a*b) (a*b*c) (m+2) ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · rw [← he]; exact ⟨b*(c*(d*tail.prod)),rfl⟩
          · rw [← he]; exact ⟨c*(d*tail.prod),by ring⟩
          · rw [← he]; exact ⟨d*tail.prod,by ring⟩
          · exact dvd_refl _

end A225868

theorem OMA.solution : OMA.R_oeis_a225868_R1.H1 := A225868.cube_alternative
