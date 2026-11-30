import AurifBlocks
/-! Processing the prime factors of an odd exponent in decreasing order
keeps the odd valuations of all witnesses already produced. -/
namespace UnitaryResearch.OrderedLayerRules
open Nat Finset
set_option maxHeartbeats 2200000

structure Hit (b u p : ℕ) : Prop where
  prime : p.Prime
  oddPrime : p≠2
  residue : p%3=2
  divides : p∣b^u+1
  valuation : Odd ((b^u+1).factorization p)

theorem valuation {b u r p : ℕ} (pr : p.Prime) (pn : p≠2) (dv : p∣b^u+1) (ro : Odd r) :
    (b^(u*r)+1).factorization p=(b^u+1).factorization p+r.factorization p := by
  letI : Fact p.Prime := ⟨pr⟩
  have no : ¬p∣b^u := by intro dd; have one := (Nat.dvd_add_right dd).mp dv; exact pr.not_dvd_one one
  have eq := padicValNat.pow_add_pow (p:=p) (x:=b^u) (y:=1) (pr.odd_of_ne_two pn) dv no ro
  simpa only [one_pow,pow_mul,Nat.factorization_def _ pr] using eq

theorem preserve {b u r p : ℕ} (h : Hit b u p) (ro : Odd r) (rp : r.Prime) (lt : r<p) : Hit b (u*r) p := by
  have dv : p∣b^(u*r)+1 := h.divides.trans (by rw [pow_mul];simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow (b^u) 1)
  have v := valuation h.prime h.oddPrime h.divides ro
  rw [Nat.factorization_eq_zero_of_not_dvd (fun d => (Nat.le_of_dvd rp.pos d).not_gt lt),add_zero] at v
  exact ⟨h.prime,h.oddPrime,h.residue,dv,v ▸ h.valuation⟩

theorem old_absent {b u r : ℕ} (ou : Odd u) (pr : r.Prime)
    (minimum : ∀ q : ℕ,q.Prime → q∣u → r≤q) (initial : ¬r∣b+1) : ¬r∣b^u+1 := by
  intro dv
  letI : Fact r.Prime := ⟨pr⟩
  let w:= -(b:ZMod r)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have pw : w^u=1 := by dsimp [w];rw [ou.neg_pow];linear_combination -z
  have nz : w≠0 := by intro h;rw [h,zero_pow ou.pos.ne'] at pw;exact zero_ne_one pw
  have cop : u.Coprime (r-1) := by
    apply Nat.coprime_of_dvd
    intro q qp du dq
    have less := Nat.le_of_dvd (show 0<r-1 by have := pr.two_le;omega) dq
    exact (minimum q qp du).not_gt (less.trans_lt (Nat.sub_lt pr.pos (by decide)))
  have one : orderOf w=1 := Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one pw) (ZMod.orderOf_dvd_card_sub_one nz))
  have eq := orderOf_eq_one_iff.mp one
  have bz : (b:ZMod r)+1=0 := by dsimp [w] at eq;linear_combination -eq
  exact initial ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact bz))

theorem higher {b u r p : ℕ} (ro : Odd r) (rp : r.Prime) (pp : p.Prime)
    (whole : p∣b^(u*r)+1) (apart : ¬p∣b^u+1) : r<p := by
  letI : Fact p.Prime := ⟨pp⟩
  let w:= -((b:ZMod p)^u)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
  push_cast at z
  rw [pow_mul] at z
  have pw : w^r=1 := by dsimp [w];rw [ro.neg_pow];linear_combination -z
  have nz : w≠0 := by intro h;rw [h,zero_pow rp.pos.ne'] at pw;exact zero_ne_one pw
  have none : w≠1 := by
    intro eq
    apply apart
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    dsimp [w] at eq
    linear_combination -eq
  have eq := (Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one pw) |>.resolve_left (fun h => none (orderOf_eq_one_iff.mp h))
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [eq] at dv
  exact (Nat.le_of_dvd (show 0<p-1 by have := pp.two_le;omega) dv).trans_lt (Nat.sub_lt pp.pos (by decide))

theorem quotient_apart {b u r G p : ℕ} (ro : Odd r) (rp : r.Prime) (pp : p.Prime) (p2 : p≠2)
    (prod : b^(u*r)+1=(b^u+1)*G) (pg : p∣G) (avoid : ¬r∣b^u+1) : ¬p∣b^u+1 := by
  intro old
  have nz : G≠0 := by rintro rfl;simp at prod
  have val := valuation pp p2 old ro
  rw [prod,Nat.factorization_mul (by positivity) nz,Finsupp.add_apply] at val
  have ne : p≠r := fun same => avoid (same ▸ old)
  have low := pp.factorization_pos_of_dvd nz pg
  rw [Nat.factorization_eq_zero_of_not_dvd (fun d => ne ((Nat.prime_dvd_prime_iff_eq pp rp).mp d))] at val
  omega

#print axioms higher
#print axioms quotient_apart
end UnitaryResearch.OrderedLayerRules
