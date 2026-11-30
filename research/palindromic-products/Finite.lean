import OMAReductions.R_oeis_a085574_R1

namespace PalProduct
open OMA.S_oeis_a085574

private def value (n k : ℕ) := n*(n+1)*(n+2)+k

/-- An even-length decimal palindrome divides the two offsets into four possible residues. -/
theorem even_length_classes {n k : ℕ} (hk : k ≤ 1)
    (hp : IsPalindrome (value n k)) (he : Even (Nat.digits 10 (value n k)).length) :
    (k = 0 ∧ (n%11 = 0 ∨ n%11 = 9 ∨ n%11 = 10)) ∨ (k = 1 ∧ n%11 = 4) := by
  have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hp) he
  have h := Nat.mod_eq_zero_of_dvd dvd
  have hmod : value n k % 11 = value (n%11) k % 11 := by
    simp [value,Nat.add_mod,Nat.mul_mod]
  rw [hmod] at h
  have hn := Nat.mod_lt n (by decide : 0<11)
  interval_cases n%11 <;> interval_cases k <;> first | decide | norm_num [value] at h

private theorem base_checks : ∀ a : Fin 79, ∀ b : Fin 64,
    let n := 64*a.val+b.val
    108 < n → n ≤ 5000 →
      (Nat.digits 10 (value n 0)).reverse ≠ Nat.digits 10 (value n 0) ∧
      (Nat.digits 10 (value n 1)).reverse ≠ Nat.digits 10 (value n 1) := by
  decide +kernel

end PalProduct

open OMA.S_oeis_a085574 PalProduct in
theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
    intro n hn htop
    let x := n*(n+1)*(n+2)
    have hx : x ≤ 999999999999 := by
      have h1 := Nat.mul_le_mul htop (by omega : n+1 ≤ 5001)
      have h2 := Nat.mul_le_mul h1 (by omega : n+2 ≤ 5002)
      dsimp [x]
      omega
    have nonempty : {k : ℕ | IsPalindrome (x+k)}.Nonempty :=
      ⟨999999999999-x,by
        change IsPalindrome (x+(999999999999-x))
        rw [show x+(999999999999-x)=999999999999 by omega]
        unfold IsPalindrome
        decide +kernel⟩
    have hit := Nat.sInf_mem nonempty
    change IsPalindrome (x+a n) at hit
    have test := base_checks ⟨n/64,by omega⟩ ⟨n%64,by omega⟩
    dsimp only at test
    rw [show 64*(n/64)+n%64=n by omega] at test
    obtain ⟨h0,h1⟩ := test hn htop
    by_contra! h
    have eq : a n = 0 ∨ a n = 1 := by omega
    rcases eq with eq|eq
    · exact h0 (by simpa only [eq,x,IsPalindrome,PalProduct.value] using hit)
    · exact h1 (by simpa only [eq,x,IsPalindrome,PalProduct.value] using hit)
