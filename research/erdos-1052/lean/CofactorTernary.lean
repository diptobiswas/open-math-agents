import CofactorPolynomial
import CofactorLogLoss
import KnownFourNine
/-! If no odd shift supplies three, its odd components other than the
power of three are one modulo six. For odd binary exponent the binary
numerator only supplies bases one or three modulo eight. -/
namespace UnitaryResearch.CofactorTernary
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorBalance
set_option maxHeartbeats 1800000
def away (n : ℕ) := (O n).erase 3
def ordinary (n : ℕ) := (away n).filter (fun p => X n p%8=1 ∨ X n p%8=3)
def extra (n : ℕ) := away n \ ordinary n
theorem odd_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yes : 3∣n) (no : ¬3∣cof n) : Odd (n.factorization 2) := by
  have pf:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,yes,hn.2.ne'⟩
  have d : 3∣X n 3 := dvd_pow_self 3 (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf;omega)
  have seed:=d.trans (dvd_prod_of_mem (X n) (mem_erase.mpr ⟨by decide,pf⟩ : 3∈O n))
  change 3∣∏p∈O n,X n p at seed
  rw [decomposition hn] at seed
  have dv:=(Nat.prime_three.dvd_mul.mp seed).resolve_right no
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two hn)
  exact ((UnitaryResearch.three_hit 2 (n.factorization 2) (by omega)).mp (by rwa [Nat.add_comm] at dv)).2

theorem six {n p : ℕ} (no : ¬3∣cof n) (hp : p∈away n) :
    1≤X n p/6 ∧ X n p=6*(X n p/6)+1 := by
  obtain ⟨pn,b⟩:=mem_erase.mp hp
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase b)
  have non : ¬3∣X n p := fun d => pn ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have non' : ¬3∣1+X n p := fun d => no (CofactorOne.supplier b Nat.prime_three (by decide) d)
  obtain ⟨u,hu⟩ : Odd (X n p) := (pp.odd_of_ne_two (ne_of_mem_erase b)).pow
  have :=(ComponentModel.component (mem_image.mpr ⟨p,b,rfl⟩)).2.2
  have rem:=Nat.mod_lt (X n p) (by decide : 0<6)
  have dec:=Nat.div_add_mod (X n p) 6
  generalize eq : X n p%6=r at rem dec
  interval_cases r <;> omega

theorem mod8 {p e : ℕ} (op : Odd p) : (p^e)%8=1 ∨ ((p^e)%8=p%8 ∧ Odd e) := by
  have pm:=Nat.mod_lt p (by decide : 0<8)
  have par : p%8%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2∣8),Nat.odd_iff.mp op]
  have sq : Nat.ModEq 8 (p^2) 1 := by
    change p^2%8=1;rw [Nat.pow_mod p]
    generalize h : p%8=z at pm par ⊢
    interval_cases z <;> first | decide +kernel | omega
  rcases Nat.even_or_odd e with ⟨k,hk⟩|od
  · left;rw [hk,←Nat.two_mul,pow_mul];simpa only [Nat.ModEq,one_pow,show 1%8=1 by decide] using sq.pow k
  · obtain ⟨k,hk⟩:=od
    refine Or.inr ⟨?_,⟨k,hk⟩⟩
    rw [hk,pow_add,pow_one,pow_mul]
    simpa only [Nat.ModEq,one_pow,one_mul] using (sq.pow k).mul (Nat.ModEq.refl p)

theorem extra_base {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (oa : Odd (n.factorization 2)) (no : ¬3∣cof n) (hp : p∈extra n) :
    p∈(cof n).primeFactors ∧ (p%24=7 ∨ p%24=13) := by
  obtain ⟨aw,out⟩:=mem_sdiff.mp hp
  have orig:=mem_of_mem_erase aw
  have p3:=ne_of_mem_erase aw
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase orig)
  have po:=pp.odd_of_ne_two (ne_of_mem_erase orig)
  have ne : ¬(X n p%8=1 ∨ X n p%8=3) := fun h => out (mem_filter.mpr ⟨aw,h⟩)
  obtain ⟨same,odd⟩:=(mod8 (e:=n.factorization p) po).resolve_left (fun eq => ne (Or.inl eq))
  change X n p%8=p%8 at same
  have notbin : ¬p∣2^n.factorization 2+1 := fun d => ne (same ▸ PrimitiveEight.residue pp (ne_of_mem_erase orig) oa d)
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase orig)
  have d : p∣∏q∈O n,X n q := (dvd_pow_self p (by omega : n.factorization p≠0)).trans (dvd_prod_of_mem (X n) orig)
  rw [decomposition hn] at d
  have pf:=Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_mul.mp d).resolve_left notbin,(positive n).ne'⟩
  have not2 : p%3≠2 := fun eq => no (CofactorOne.supplier orig Nat.prime_three (by decide) ((UnitaryResearch.three_hit p _ (by omega)).mpr ⟨eq,odd⟩))
  have not0 : ¬3∣p := fun v => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp v).symm
  have skip1 : p%8≠1 := fun h => ne (Or.inl (same.trans h))
  have skip3 : p%8≠3 := fun h => ne (Or.inr (same.trans h))
  have oddp:=Nat.odd_iff.mp po
  have res3 : p%24%3=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣24)];omega
  have res8 : p%24%8=5 ∨ p%24%8=7 := by rw [Nat.mod_mod_of_dvd _ (by decide : 8∣24)];omega
  have small:=Nat.mod_lt p (by decide : 0<24)
  refine ⟨pf,?_⟩
  generalize h : p%24=t at res3 res8 small ⊢
  interval_cases t <;> omega
#print axioms extra_base
end UnitaryResearch.CofactorTernary
