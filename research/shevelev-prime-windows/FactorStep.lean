import OMAReductions.R_oeis_a145300_R1

namespace PrimeWindows
open Real

lemma identify_factors {p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hd : 1 < d) (hde : d ≤ e) (h : d*e = p*q) :
    d=p ∧ e=q := by
  have original := h
  have hpdiv : p ∣ d*e := ⟨q,h⟩
  rcases hp.dvd_mul.mp hpdiv with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk, Nat.mul_assoc] at h
    have heq := Nat.eq_of_mul_eq_mul_left hp.pos h
    have ediv : e ∣ q := ⟨k, by rw [← heq, Nat.mul_comm]⟩
    rcases (Nat.dvd_prime hq).mp ediv with he | he
    · omega
    · subst e
      have := Nat.eq_of_mul_eq_mul_right hq.pos original
      exact ⟨this,rfl⟩
  · rw [hk, Nat.mul_left_comm] at h
    have heq := Nat.eq_of_mul_eq_mul_left hp.pos h
    have ddiv : d ∣ q := ⟨k, heq.symm⟩
    rcases (Nat.dvd_prime hq).mp ddiv with hd' | hd'
    · omega
    · have orig : d*e=p*q := by rw [hk, Nat.mul_left_comm, heq]
      rw [hd',Nat.mul_comm q e] at orig
      have ep := Nat.eq_of_mul_eq_mul_right hq.pos orig
      omega

lemma midpoint {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ≤ q)
    (pass : IsSquare (⌈Real.sqrt ((q*p : ℕ):ℝ)⌉₊^2 - q*p)) :
    2*⌈Real.sqrt ((q*p : ℕ):ℝ)⌉₊ = p+q := by
  let c := ⌈Real.sqrt ((q*p : ℕ):ℝ)⌉₊
  change 2*c=p+q
  change IsSquare (c^2-q*p) at pass
  obtain ⟨t, ht⟩ := pass
  have sr := Real.sq_sqrt (x := ((q*p:ℕ):ℝ)) (by positivity)
  have lower : Real.sqrt ((q*p:ℕ):ℝ) ≤ (c:ℝ) := Nat.le_ceil _
  have upper : (c:ℝ) < Real.sqrt ((q*p:ℕ):ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hle : q*p ≤ c^2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) lower 2
    rw [sr] at this;exact_mod_cast this
  have hc : c^2=q*p+t*t := by omega
  have qp : 0<q*p := Nat.mul_pos hq.pos hp.pos
  have htlt : t<c := by
    by_contra! hg
    have := Nat.pow_le_pow_left hg 2
    nlinarith
  obtain ⟨d,hd⟩ : ∃ d, c=d+t := ⟨c-t,by omega⟩
  have fac : d*(d+2*t)=p*q := by rw [hd] at hc;nlinarith
  have dgt : 1<d := by
    by_contra! hu
    have d1 : d=1 := by omega
    rw [d1] at hd fac
    have lt : (t:ℝ)<Real.sqrt ((q*p:ℕ):ℝ) := by
      rw [hd, Nat.cast_add, Nat.cast_one] at upper
      linarith
    have sq := pow_lt_pow_left₀ lt (by positivity : 0 ≤ (t:ℝ)) (by decide : 2 ≠ 0)
    rw [sr] at sq
    have small : t^2<q*p := by exact_mod_cast sq
    have pql : 9 ≤ p*q := by nlinarith [Nat.mul_le_mul hp3 (show 3 ≤ q by omega)]
    have t3 : 3 ≤ t := by omega
    nlinarith [Nat.mul_le_mul t3 (le_refl t)]
  have pair := identify_factors hp hq hpq dgt (by omega) fac
  omega

lemma square_test {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hpq : p ≤ q) :
    IsSquare (⌈Real.sqrt ((q*p : ℕ):ℝ)⌉₊^2-q*p) ↔
      Real.sqrt q - Real.sqrt p < Real.sqrt 2 := by
  let s := Real.sqrt ((q*p:ℕ):ℝ)
  have mul : s = Real.sqrt q * Real.sqrt p := by
    dsimp [s];push_cast;rw [Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ))]
  have sp := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have sqr := Real.sq_sqrt (show 0 ≤ (q:ℝ) by positivity)
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ord : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast hpq)
  have gap : (Real.sqrt q - Real.sqrt p)^2 = (p:ℝ)+q-2*s := by rw [mul];nlinarith
  constructor
  · intro h
    have mid := midpoint hp hp3 hq hpq h
    change 2*⌈s⌉₊=p+q at mid
    have mid' : 2*(⌈s⌉₊:ℝ)=(p:ℝ)+q := by exact_mod_cast mid
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ s by exact Real.sqrt_nonneg _)
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  · intro h
    have g2 := pow_lt_pow_left₀ h (sub_nonneg.mpr ord) (by decide : 2 ≠ 0)
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
    let m := u+v+1
    have mid : 2*m=p+q := by dsimp [m];omega
    have mid' : 2*(m:ℝ)=(p:ℝ)+q := by exact_mod_cast mid
    have sl : s ≤ m := by nlinarith [sq_nonneg (Real.sqrt q - Real.sqrt p)]
    have su : (m:ℝ)<s+1 := by nlinarith
    have cm : ⌈s⌉₊=m := by
      apply le_antisymm (Nat.ceil_le.mpr sl)
      by_contra! bad
      have b : (⌈s⌉₊:ℝ)+1 ≤ m := by exact_mod_cast (show ⌈s⌉₊+1 ≤ m by omega)
      linarith [Nat.le_ceil s]
    change IsSquare (⌈s⌉₊^2-q*p)
    rw [cm]
    refine ⟨v-u,?_⟩
    have uv : u ≤ v := by omega
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le uv
    have id : m^2=q*p+w*w := by dsimp [m];rw [hu,hv,hw];ring
    have : v-u=w := by omega
    rw [this,id,Nat.add_sub_cancel_left]

end PrimeWindows

theorem OMA.solution : OMA.R_oeis_a145300_R1.H1 := by
  intro p q hp hp3 hq hpq
  exact PrimeWindows.square_test hp hp3 hq hpq
