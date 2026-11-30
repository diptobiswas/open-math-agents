import ExchangeClosure

/-! A bounded descent rank excludes arbitrarily long component-exchange
chains, starting even from a hypothetical unknown unitary perfect number. -/
namespace UnitaryResearch.ExchangeHeight
open UnitaryResearch.OneComponent UnitaryResearch.ExchangeClosure

private theorem vthree_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) : 0<n.factorization 3 := by
  have dvd := (UnitaryResearch.three_hit 2 _ odd.pos.ne').mpr ⟨by decide,odd⟩
  have comp := UnitaryResearch.SieveConstraints.shifted_component_dvd hn (UnitaryResearch.BinaryLayers.two_mem odd)
  exact Nat.prime_three.factorization_pos_of_dvd hn.2.ne'
    ((Nat.prime_three.dvd_mul.mp (dvd.trans comp)).resolve_left (by decide))

private theorem no_factor {n y r : ℕ} (pr : r.Prime) (cop : y.Coprime n) (div : r∣n) : ¬r∣y :=
  pr.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left div)

private theorem updated {n v r : ℕ} (h : Move n v) (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (div : r∣n) :
    v.factorization r=n.factorization r + if r=h.p then h.s else 0 := by
  obtain ⟨_,eq,cop⟩ := data_of_move h
  conv_lhs => rw [eq]
  rw [Nat.factorization_mul (mul_ne_zero hn.2.ne' (pow_ne_zero _ h.pp.ne_zero)) (pow_ne_zero _ h.qp.ne_zero),
    Nat.factorization_mul hn.2.ne' (pow_ne_zero _ h.pp.ne_zero),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (no_factor pr cop div),add_zero]
  split_ifs with he
  · rw [he,Nat.factorization_pow_self h.pp]
  · have nd : ¬r∣h.p := fun d => he ((Nat.prime_dvd_prime_iff_eq pr h.pp).mp d)
    rw [Nat.factorization_eq_zero_of_not_dvd (fun d => nd (pr.dvd_of_dvd_pow d))]

def binaryRank (a b : ℕ) := if b=0 then 4 else if a%2=0 then 0 else if a%3=0 then 3 else a%3
def ternaryRank (b : ℕ) := if b=0 ∨ b%2=1 then 1 else 0
def rank (n : ℕ) := binaryRank (n.factorization 2) (n.factorization 3)+ternaryRank (n.factorization 3)

theorem rank_le_five (n : ℕ) : rank n≤5 := by
  unfold rank binaryRank ternaryRank
  split_ifs <;> omega

private theorem nine_dvd {c : ℕ} (odd : Odd c) (three : 3∣c) : 9∣2^c+1 := by
  obtain ⟨l,rfl⟩ := three
  have lo : Odd l := by rw [Nat.odd_iff] at odd ⊢; omega
  rw [pow_mul]
  norm_num only [show (2:ℕ)^3=8 by decide]
  simpa only [one_pow,show 8+1=9 by decide] using lo.nat_add_dvd_pow_add_pow 8 1

private theorem start_rank (a A B : ℕ) (hB : 0<B) :
    binaryRank A B+ternaryRank B < binaryRank a 0+ternaryRank 0 := by
  simp [binaryRank,ternaryRank,hB.ne']
  split_ifs <;> omega

private theorem one_rank (a b : ℕ) (hb : 0<b) (odd : a%2=1) :
    binaryRank (a+1) b+ternaryRank b < binaryRank a b+ternaryRank b := by
  have even : (a+1)%2=0 := by omega
  simp [binaryRank,hb.ne',odd,even]
  split_ifs <;> omega

private theorem two_rank (a b : ℕ) (hb : 0<b) (odd : a%2=1) (non3 : (a+2)%3≠0) :
    binaryRank (a+2) b+ternaryRank b < binaryRank a b+ternaryRank b := by
  have odd' : (a+2)%2=1 := by omega
  simp [binaryRank,hb.ne',odd,odd',non3]
  split_ifs <;> omega

private theorem three_rank (a b : ℕ) (hb : 0<b) (odd : b%2=1) :
    binaryRank a (b+1)+ternaryRank (b+1) < binaryRank a b+ternaryRank b := by
  have even : (b+1)%2=0 := by omega
  simp [binaryRank,ternaryRank,hb.ne',odd,even]

theorem decreases {n v : ℕ} (h : Move n v) (hn : Erdos1052.IsUnitaryPerfect n)
    (hv : Erdos1052.IsUnitaryPerfect v) : rank v < rank n := by
  let a := n.factorization 2
  let b := n.factorization 3
  let A := v.factorization 2
  let B := v.factorization 3
  let y := h.q^h.f
  change binaryRank A B + ternaryRank B < binaryRank a b + ternaryRank b
  obtain ⟨old,_,cop⟩ := data_of_move h
  have bal := equation h hn hv
  change (h.p^h.s-1)*y=h.p^(h.e+h.s)+1 at bal
  have opts := shape h.pp h.sp bal
  have d2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have ny2 := no_factor Nat.prime_two cop d2
  have d3 (h : 0<b) : 3∣n := Nat.dvd_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h.ne')
  have ny3 (h : 0<b) : ¬3∣y := no_factor Nat.prime_three cop (d3 h)
  have ua : A=a+(if 2=h.p then h.s else 0) := updated h hn Nat.prime_two d2
  have ub (hb : 0<b) : B=b+(if 3=h.p then h.s else 0) := updated h hn Nat.prime_three (d3 hb)
  rcases opts with ⟨p,s|s⟩|⟨p,s⟩
  · have e : h.e=a := by simpa only [a,p] using old.symm
    simp [p,s] at ua
    norm_num [p,s,e] at bal
    by_cases bz : b=0
    · have ae : a%2=0 := by
        by_contra bad
        have := vthree_pos hn (Nat.odd_iff.mpr (show a%2=1 by omega))
        change 0<b at this
        omega
      have bo := vthree_pos hv (Nat.odd_iff.mpr (show A%2=1 by omega))
      change 0<B at bo
      rw [bz]
      exact start_rank a A B bo
    · have bp : 0<b := Nat.pos_of_ne_zero bz
      have same : B=b := by simpa [p] using ub bp
      have ao : a%2=1 := by
        by_contra wrong
        have hit := (UnitaryResearch.three_hit 2 (a+1) (by omega)).mpr ⟨by decide,Nat.odd_iff.mpr (by omega)⟩
        have yy : y=2^(a+1)+1 := bal
        exact ny3 bp (by rw [yy,add_comm]; exact hit)
      rw [same,ua]
      exact one_rank a b bp ao
  · have e : h.e=a := by simpa only [a,p] using old.symm
    simp [p,s] at ua
    norm_num [p,s,e] at bal
    have div : 3∣1+2^(a+2) := ⟨y,by omega⟩
    have oddA := ((UnitaryResearch.three_hit 2 _ (by omega : a+2≠0)).mp div).2
    have ao : a%2=1 := by rw [Nat.odd_iff] at oddA; omega
    have bp : 0<b := vthree_pos hn (Nat.odd_iff.mpr ao)
    have same : B=b := by simpa [p] using ub bp
    have non3 : (a+2)%3≠0 := by
      intro hz
      have nine := nine_dvd oddA (Nat.dvd_of_mod_eq_zero hz)
      exact ny3 bp (by omega)
    rw [same,ua]
    exact two_rank a b bp ao non3
  · have e : h.e=b := by simpa only [b,p] using old.symm
    have bp : 0<b := e ▸ h.ep
    have same : A=a := by simpa [p] using ua
    have newB : B=b+1 := by simpa [p,s] using ub bp
    norm_num [p,s,e] at bal
    have odd : b%2=1 := by
      by_contra wrong
      have inc : Odd (b+1) := Nat.odd_iff.mpr (by omega)
      have four : 4∣3^(b+1)+1 := by simpa using inc.nat_add_dvd_pow_add_pow 3 1
      exact ny2 (by omega)
    rw [same,newB]
    exact three_rank a b bp odd

#print axioms decreases
end UnitaryResearch.ExchangeHeight
