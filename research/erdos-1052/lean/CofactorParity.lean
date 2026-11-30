import CofactorPairModel
/-! Two repeated primes in a two-prime cofactor would force reciprocal
divisibility incompatible with parity or quadratic reciprocity. -/
namespace UnitaryResearch.CofactorParity
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorPairModel
set_option maxHeartbeats 1900000

theorem four {p i : ℕ} (pr : p.Prime) (pn : p≠2) (eq : p+1=2^i) : p%4=3 := by
  have hi : 2 ≤ i := by by_contra! low;interval_cases i <;> norm_num at eq <;> have := pr.two_le <;> omega
  have d : 4∣p+1 := eq ▸ pow_dvd_pow 2 hi
  omega
theorem even_shift {p q e i j : ℕ} (pp : p.Prime) (pn : p≠2) (qp : q.Prime) (qn : q≠2)
    (ev : Even e) (eq : p^e+1=2^i*q^j) : i=1 := by
  obtain ⟨s,hs⟩:=ev
  obtain ⟨k,hk⟩:=(pp.odd_of_ne_two pn).pow (n:=s)
  obtain ⟨w,hw⟩:=(qp.odd_of_ne_two qn).pow (n:=j)
  rw [hs,pow_add,hk,hw] at eq
  have rem : (2*k+1)*(2*k+1)+1=4*(k*k+k)+2 := by ring
  rw [rem] at eq
  have small : ¬2 ≤ i := by
    intro high
    have dv : 4∣2^i*(2*w+1) := dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
    omega
  interval_cases i <;> norm_num at eq ⊢ <;> omega

theorem impossible_square {p q e : ℕ} (pp : p.Prime) (res : p%4=3) (dv : p∣q^e+1) : ¬IsSquare (q:ZMod p) := by
  letI : Fact p.Prime:=⟨pp⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have neg : (q:ZMod p)^e= -1 := by linear_combination z
  intro sq
  exact (ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e)) res

theorem opposite_odd {p q e : ℕ} (pp : p.Prime) (res : p%4=3) (dv : p∣q^e+1) : Odd e := by
  letI : Fact p.Prime:=⟨pp⟩
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have neg : (q:ZMod p)^e= -1 := by linear_combination z
  apply (Nat.even_or_odd e).resolve_left
  rintro ⟨k,ek⟩
  rw [ek,pow_add] at neg
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨_,neg.symm⟩ res

theorem not_both {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pair : (CofactorBalance.cof n).primeFactors={p,q})
    (ne : p≠q) (rp : 2≤n.factorization p) (rq : 2≤n.factorization q) : False := by
  have pf : p∈(CofactorBalance.cof n).primeFactors := pair ▸ mem_insert_self ..
  have qf : q∈(CofactorBalance.cof n).primeFactors := pair ▸ mem_insert_of_mem (mem_singleton_self q)
  have pp:=Nat.prime_of_mem_primeFactors pf
  have qp:=Nat.prime_of_mem_primeFactors qf
  have pn:=ne_of_mem_erase (base hn pf)
  have qn:=ne_of_mem_erase (base hn qf)
  obtain ⟨l⟩:=link hn pair ne rp
  obtain ⟨r⟩:=link hn (pair.trans (pair_comm p q)) ne.symm rq
  have dq : q∣p^n.factorization p+1 := l.eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q l.pos.ne') _
  have dp : p∣q^n.factorization q+1 := r.eq ▸ dvd_mul_of_dvd_right (dvd_pow_self p r.pos.ne') _
  have pmod (o : Odd (n.factorization p)) := four pp pn (OddPowerQuotient.shape pp pn qp qn o rp l.eq)
  have qmod (o : Odd (n.factorization q)) := four qp qn (OddPowerQuotient.shape qp qn pp pn o rq r.eq)
  have qr (pm : p%4=3) (qm : q%4=3) : False := by
    letI : Fact p.Prime:=⟨pp⟩
    letI : Fact q.Prime:=⟨qp⟩
    exact impossible_square pp pm dp ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three pm qm ne).mpr (impossible_square qp qm dq))
  rcases Nat.even_or_odd (n.factorization p) with ep|op
  · rcases Nat.even_or_odd (n.factorization q) with eq|oq
    · have p3 : p≠3 := fun eq3 => by have := opposite_odd pp (show p%4=3 by omega) dp;exact (Nat.not_even_iff_odd.mpr this) eq
      have q3 : q≠3 := fun eq3 => by have := opposite_odd qp (show q%4=3 by omega) dq;exact (Nat.not_even_iff_odd.mpr this) ep
      have pgt : 4≤p := by have := pp.two_le;omega
      have qgt : 4≤q := by have := qp.two_le;omega
      have x:=l.eq
      have y:=r.eq
      rw [even_shift pp pn qp qn ep x,pow_one] at x
      rw [even_shift qp qn pp pn eq y,pow_one] at y
      have clos (a b E F i j : ℕ) (ag : 4≤a) (bg : 4≤b) (ib : i≤E) (jb : j≤F)
          (x : a^E+1=2*b^j) (y : b^F+1=2*a^i) (xp : 1<a^E) : False := by
        by_cases ie : i=E
        · by_cases jf : j=F
          · rw [ie] at y;rw [jf] at x;omega
          · have grow := Nat.pow_le_pow_right (by omega : 0<b) (show j+1≤F by omega)
            rw [pow_succ] at grow;rw [ie] at y
            nlinarith only [grow,x,y,Nat.mul_le_mul_left (b^j) bg]
        · have grow := Nat.pow_le_pow_right (by omega : 0<a) (show i+1≤E by omega)
          rw [pow_succ] at grow
          have weak:=Nat.pow_le_pow_right (by omega : 0<b) jb
          nlinarith only [grow,weak,x,y,Nat.mul_le_mul_left (a^i) ag]
      exact clos p q _ _ _ _ pgt qgt r.cap l.cap x y ((show 1<p by omega).trans_le (Nat.le_self_pow (by omega) p))
    · exact qr (pmod (opposite_odd qp (qmod oq) dq)) (qmod oq)
  · exact qr (pmod op) (qmod (opposite_odd pp (pmod op) dp))
#print axioms not_both
end UnitaryResearch.CofactorParity
