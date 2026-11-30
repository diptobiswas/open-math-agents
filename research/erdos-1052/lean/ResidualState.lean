import ComponentModel
/-! The exact residual abundancy equation after an arbitrary collection of odd
prime powers has been selected. The complementary prime powers are unbounded. -/
namespace UnitaryResearch.ResidualState
open Finset UnitaryResearch.ComponentModel
set_option maxHeartbeats 1000000

def bottom (S : Finset ℕ) := ∏ q∈S,q
def top (S : Finset ℕ) := ∏ q∈S,(q+1)
structure State (S : Finset ℕ) (N D t U : ℕ) : Prop where
  cop : N.Coprime D
  den : 0<D
  floor : ∀ q∈S,t≤q
  basic : ∀ q∈S, Odd q ∧ IsPrimePow q ∧ 3≤q
  pairwise : ∀ q∈S,∀ r∈S,q≠r → q.Coprime r
  past : ∀ q∈S,U.Coprime q
  eqn : D*top S=N*bottom S

theorem root {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a) :
    State (P n) (2^(a+1)) (2^a+1) 3 2 ∧ 2^a*bottom (P n)=n := by
  have a0 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (two hn)
  have a1 : 0<a := ha ▸ a0
  have ev : 2∣2^a := dvd_pow_self 2 a1.ne'
  have od : ¬2∣2^a+1 := by omega
  have eq := UnitaryResearch.unitary_product hn
  have pro := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  rw [←mul_prod_erase _ _ (two hn),ha] at eq pro
  have bot : bottom (P n)=∏ p∈O n,X n p := by
    unfold bottom P
    rw [prod_image inject]
  have tp : top (P n)=∏ p∈O n,(1+X n p) := by
    unfold top P
    rw [prod_image inject]
    exact prod_congr rfl (fun _ _ => Nat.add_comm ..)
  have num : 2^a*bottom (P n)=n := by rw [bot]; exact pro
  refine ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr od).pow_left _,Nat.succ_pos _,
    fun q h => (component h).2.2,fun _ h => component h,fun _ h _ k => coprime h k,
    fun _ h => Nat.prime_two.coprime_iff_not_dvd.mpr (component h).1.not_two_dvd_nat,?_⟩,num⟩
  rw [tp,add_comm (2^a) 1]
  change (1+2^a)*(∏ p∈O n,(1+X n p))=2*n at eq
  rw [eq,pow_succ]
  calc 2*n = 2*(2^a*bottom (P n)) := congrArg (2*·) num.symm
       _ = _ := by ring

theorem positive {S N D t U} (st : State S N D t U) : 0<bottom S :=
  prod_pos (fun q h => by have := (st.basic q h).2.2; omega)

theorem demand {S N D t U} (st : State S N D t U) : D∣bottom S := by
  apply st.cop.symm.dvd_of_dvd_mul_left
  rw [←st.eqn]
  exact dvd_mul_right _ _

theorem clean {S N D t U} (st : State S N D t U) : U.Coprime D :=
  (Nat.coprime_prod_right_iff.mpr st.past).coprime_dvd_right (demand st)

theorem budget {S N D t U b} (st : State S N D t U) (cap : ¬2^(b+1)∣N) : S.card≤b := by
  have dv : 2^S.card∣top S := by
    unfold top
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun q h => by obtain ⟨v,eq⟩ := (st.basic q h).1; omega)
  have odd : (2^S.card).Coprime (bottom S) :=
    (Nat.coprime_prod_right_iff.mpr (fun q h => Nat.prime_two.coprime_iff_not_dvd.mpr
      (st.basic q h).1.not_two_dvd_nat)).pow_left _
  have full := dv.trans (dvd_mul_left (top S) D)
  rw [st.eqn] at full
  by_contra! large
  exact cap ((pow_dvd_pow 2 large).trans (odd.dvd_of_dvd_mul_right full))

theorem descend {S N D t U q N' D'} (st : State S N D t U) (hq : q∈S)
    (lo : ∀ r∈S,q≤r) (cp : N'.Coprime D') (pos : 0<D')
    (red : N'*(D*(q+1))=D'*(N*q)) : State (S.erase q) N' D' (q+1) (U*q) := by
  have ez := st.eqn
  have a : top S=(q+1)*top (S.erase q) := (mul_prod_erase S (fun r => r+1) hq).symm
  have b : bottom S=q*bottom (S.erase q) := (mul_prod_erase S id hq).symm
  rw [a,b] at ez
  refine ⟨cp,pos,fun r h => by have := lo r (mem_of_mem_erase h); have := ne_of_mem_erase h; omega,
    fun _ h => st.basic _ (mem_of_mem_erase h),fun _ h _ k => st.pairwise _ (mem_of_mem_erase h) _ (mem_of_mem_erase k),
    fun r h => Nat.Coprime.mul_left (st.past r (mem_of_mem_erase h))
      (st.pairwise q hq r (mem_of_mem_erase h) (ne_of_mem_erase h).symm),?_⟩
  have pos0 : 0<D*(q+1) := Nat.mul_pos st.den (by omega)
  apply Nat.eq_of_mul_eq_mul_left pos0
  calc (D*(q+1))*(D'*top (S.erase q)) = D'*(D*((q+1)*top (S.erase q))) := by ring
       _ = (D'*(N*q))*bottom (S.erase q) := by rw [ez]; ring
       _ = _ := by rw [←red]; ring

theorem min_two_budget {S N D t U q b} (st : State S N D t U) (hq : q∈S) (cap : ¬2^(b+1)∣N) :
    ¬2^(b+1)∣q+1 := by
  intro bad
  have odd : (2^(b+1)).Coprime (bottom S) :=
    (Nat.coprime_prod_right_iff.mpr (fun u h => Nat.prime_two.coprime_iff_not_dvd.mpr
      (st.basic u h).1.not_two_dvd_nat)).pow_left _
  have d := bad.trans ((dvd_prod_of_mem (fun r => r+1) hq).trans (dvd_mul_left (top S) D))
  rw [st.eqn] at d
  exact cap (odd.dvd_of_dvd_mul_right d)

#print axioms root
#print axioms budget
#print axioms descend
end UnitaryResearch.ResidualState
