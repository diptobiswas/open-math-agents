import EffectiveCount

/-! The reduced denominator of the abundancy of every selection of odd
prime-power components must be supplied by the complementary numerators. -/
namespace UnitaryResearch.CutBalance
open Finset
set_option maxHeartbeats 2000000
def denominator (n : ℕ) (T : Finset ℕ) := ∏ p∈T,p^n.factorization p
def numerator (n : ℕ) (T : Finset ℕ) := ∏ p∈T,(1+p^n.factorization p)
def inflow (n : ℕ) (T : Finset ℕ) := denominator n T / (denominator n T).gcd (numerator n T)

theorem cut {n h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (sub : T⊆n.primeFactors.erase 2) (twos : 2^h∣numerator n T) :
    inflow n T∣denominator n T ∧ inflow n T∣numerator n (n.primeFactors\T) ∧
    2^h < 2*inflow n T := by
  classical
  let N := n.primeFactors
  let V := N\T
  let D := denominator n T
  let U := numerator n T
  let C := D.gcd U
  let I := D/C
  let J := U/C
  have ts : T⊆N := fun _ hp => mem_of_mem_erase (sub hp)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have live : V.Nonempty := ⟨2,mem_sdiff.mpr ⟨two,fun ht => (ne_of_mem_erase (sub ht)) rfl⟩⟩
  have dpos : 0<D := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (ts hp)).pos _)
  have cpos : 0<C := Nat.gcd_pos_of_pos_left _ dpos
  have eqD : C*I=D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eqU : C*J=U := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have wholeD := prod_sdiff (f:=fun p : ℕ => p^n.factorization p) ts
  have wholeU := prod_sdiff (f:=fun p : ℕ => 1+p^n.factorization p) ts
  change denominator n V*D=denominator n N at wholeD
  change numerator n V*U=numerator n N at wholeU
  have dTotal : denominator n N=n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have uTotal : numerator n N=2*n := UnitaryResearch.unitary_product hn
  have balance : numerator n V*U=2*(denominator n V*D) := by rw [wholeU,wholeD,uTotal,dTotal]
  have below : denominator n V<numerator n V := prod_lt_prod_of_nonempty
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
    (fun _ _ => by omega) live
  have upos : 0<U := prod_pos (fun _ _ => by omega)
  have deficit : U<2*D := by
    by_contra! bad
    have m := Nat.mul_le_mul_left (numerator n V) bad
    nlinarith only [balance,m,Nat.mul_lt_mul_of_pos_right below dpos]
  have reduced : J<2*I := by
    by_contra! bad
    have m := Nat.mul_le_mul_left C bad
    nlinarith only [m,eqU,eqD,deficit]
  have source : I∣J*numerator n V := by
    apply Nat.dvd_of_mul_dvd_mul_left cpos
    have dvd : D∣numerator n V*U := by rw [balance]; exact dvd_mul_of_dvd_right (dvd_mul_left D _) _
    simpa only [←eqD,←eqU,mul_assoc,mul_left_comm,mul_comm] using dvd
  have cop : I.Coprime J := Nat.coprime_div_gcd_div_gcd cpos
  have oddD : Odd D := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    obtain ⟨p,hp,hit⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (even_iff_two_dvd.mp ev)
    exact (ne_of_mem_erase (sub hp)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors (ts hp))).mp
      (Nat.prime_two.dvd_of_dvd_pow hit)).symm
  have oddC : Odd C := by
    obtain ⟨v,ev⟩ := Nat.gcd_dvd_left D U
    exact (Nat.odd_mul.mp (ev ▸ oddD)).1
  have cop2 := (Nat.prime_two.coprime_iff_not_dvd.mpr oddC.not_two_dvd_nat).pow_left h
  have twoJ : 2^h∣J := cop2.dvd_of_dvd_mul_left (eqU ▸ twos)
  have jp : 0<J := by
    by_contra no
    have zero : J=0 := Nat.eq_zero_of_not_pos no
    rw [zero,mul_zero] at eqU
    exact upos.ne' eqU.symm
  exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _),cop.dvd_of_dvd_mul_left source,(Nat.le_of_dvd jp twoJ).trans_lt reduced⟩

theorem cardinal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (sub : T⊆n.primeFactors.erase 2) : 2^T.card < 2*inflow n T := by
  apply (cut hn sub ?_).2.2
  unfold numerator
  rw [←prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have odd := ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase (sub hp))).odd_of_ne_two (ne_of_mem_erase (sub hp))).pow (n:=n.factorization p)
  obtain ⟨u,eq⟩ := odd
  omega

#print axioms cut
#print axioms cardinal
end UnitaryResearch.CutBalance
