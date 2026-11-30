import ConflictPairs

/-! Construct disjoint divisibility conflicts on odd binary exponents. The
construction combines Dirichlet's theorem, the supplement at two and LTE. -/
namespace UnitaryResearch.ConflictProgressions
open Finset UnitaryResearch.ConflictPairs UnitaryResearch.SplitModel
set_option maxHeartbeats 3000000

def Cover (S T : Finset ℕ) := ∀ p∈S,∀ r∈S,r∣p+1 → p∈T ∨ r∈T

theorem matching_above (L k : ℕ) : ∃ S : Finset ℕ,(∀ p∈S,L < p ∧ p.Prime ∧ p%8=3) ∧
    (∀ T : Finset ℕ,Cover S T → k ≤ (S∩T).card) := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,pr,old⟩ := ih
    obtain ⟨r,p,big,pg,rp,pp,rm,pm,dv⟩ := pair_above (max L (S.sup id))
    have rg := (le_max_right L (S.sup id)).trans_lt big
    have above := (le_max_left L (S.sup id)).trans_lt big
    let V := insert p (insert r S)
    have sub : S⊆V := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
    have pv : p∈V := mem_insert_self _ _
    have rv : r∈V := mem_insert_of_mem (mem_insert_self _ _)
    refine ⟨V,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with eq|hr
      · exact eq ▸ ⟨above.trans pg,pp,pm⟩
      rcases mem_insert.mp hr with eq|hs
      · exact eq ▸ ⟨above,rp,rm⟩
      · exact pr x hs
    · intro T cov
      have cnt := old T (fun u hu v hv => cov u (sub hu) v (sub hv))
      have next (x : ℕ) (big : S.sup id < x) (xt : x∈T) (xv : x∈V) : k+1 ≤ (V∩T).card := by
        have notmem : x∉S∩T := fun h => big.not_ge (le_sup (f:=id) (mem_inter.mp h).1)
        have inc : insert x (S∩T)⊆V∩T := insert_subset (mem_inter.mpr ⟨xv,xt⟩)
          (fun q hq => mem_inter.mpr ⟨sub (mem_inter.mp hq).1,(mem_inter.mp hq).2⟩)
        have num := card_le_card inc
        rw [card_insert_of_notMem notmem] at num
        omega
      exact (cov p pv r rv dv).elim (fun h => next p (rg.trans pg) h pv) (fun h => next r rg h rv)

theorem matching (k : ℕ) : ∃ S : Finset ℕ,(∀ p∈S,p.Prime ∧ p%8=3) ∧
    (∀ T : Finset ℕ,Cover S T → k ≤ (S∩T).card) := by
  obtain ⟨S,pr,mc⟩ := matching_above 0 k
  exact ⟨S,fun p hp => (pr p hp).2,mc⟩

theorem lift {p b u : ℕ} (pr : p.Prime) (pn : p≠2) (dvd : p∣2^b+1) (odd : Odd u) :
    (2^(b*u)+1).factorization p=(2^b+1).factorization p+u.factorization p := by
  haveI : Fact p.Prime := ⟨pr⟩
  have nx : ¬p∣2^b := fun d => pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  have le := padicValNat.pow_add_pow (p:=p) (x:=2^b) (y:=1) (pr.odd_of_ne_two pn) dvd nx odd
  simpa only [one_pow,pow_mul,Nat.factorization_def _ pr] using le

private theorem odd_product (S : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p∈S,Odd (f p)) : Odd (∏ p∈S,f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    rw [prod_insert out]
    exact (h p (mem_insert_self _ _)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))

theorem init (S : Finset ℕ) (pr : ∀ p∈S,p.Prime ∧ p%8=3) :
    ∃ b : ℕ,Odd b ∧ ∀ p∈S,p∣2^b+1 := by
  let b := ∏ p∈S,p/2
  have odd p (hp : p∈S) := (minus_two (pr p hp).1 (pr p hp).2).1
  have bo : Odd b := odd_product S (fun p => p/2) odd
  refine ⟨b,bo,?_⟩
  intro p hp
  have dv : p/2∣b := dvd_prod_of_mem (fun p : ℕ => p/2) hp
  obtain ⟨t,eq⟩ := dv
  have todd :=  (Nat.odd_mul.mp (eq ▸ bo)).2
  have rel := todd.nat_add_dvd_pow_add_pow (2^(p/2)) 1
  rw [one_pow,←pow_mul,←eq] at rel
  exact (minus_two (pr p hp).1 (pr p hp).2).2.trans rel

theorem adjust (S : Finset ℕ) (pr : ∀ p∈S,p.Prime ∧ p%8=3) :
    ∃ A : ℕ,Odd A ∧ ∀ p∈S, p∣2^A+1 ∧ Odd ((2^A+1).factorization p) := by
  classical
  obtain ⟨b,bo,hit⟩ := init S pr
  let J := S.filter (fun p => ¬Odd ((2^b+1).factorization p))
  let d := ∏ p∈J,p
  have od p (hp : p∈J) : Odd p := (pr p (mem_filter.mp hp).1).1.odd_of_ne_two
    (by have := (pr p (mem_filter.mp hp).1).2; omega)
  have odd : Odd d := odd_product J id od
  refine ⟨b*d,bo.mul odd,?_⟩
  intro p hp
  have pp := (pr p hp).1
  have pn : p≠2 := by have := (pr p hp).2; omega
  have force := lift pp pn (hit p hp) odd
  have more := odd.nat_add_dvd_pow_add_pow (2^b) 1
  rw [one_pow,←pow_mul] at more
  refine ⟨(hit p hp).trans more,?_⟩
  rw [force]
  have sum : d.factorization p=∑ r∈J,r.factorization p := by
    unfold d
    rw [Nat.factorization_prod (fun r hr => (pr r (mem_filter.mp hr).1).1.ne_zero),Finsupp.finsetSum_apply]
  have other r (hr : r∈J) (ne : r≠p) : r.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp (pr r (mem_filter.mp hr).1).1).mp h).symm)
  by_cases yes : p∈J
  · have e : d.factorization p=1 := sum.trans ((sum_eq_single_of_mem p yes other).trans pp.factorization_self)
    rw [e]
    have no := (mem_filter.mp yes).2
    rw [Nat.odd_iff] at no ⊢
    omega
  · have e : d.factorization p=0 := sum.trans (sum_eq_zero (fun r hr => other r hr (fun e => yes (e ▸ hr))))
    rw [e,add_zero]
    by_contra no
    exact yes (mem_filter.mpr ⟨hp,no⟩)

theorem large_progression (L k : ℕ) : ∃ A M : ℕ,Odd A ∧ 0 < M ∧ Even M ∧
    ∀ j n : ℕ,Erdos1052.IsUnitaryPerfect n → n.factorization 2=A*(M*j+1) → k ≤ ((shared n).filter (fun r => L < r)).card := by
  classical
  obtain ⟨S,good,mc⟩ := matching_above L k
  have pr p (hp : p∈S) := (good p hp).2
  obtain ⟨A,ao,info⟩ := adjust S pr
  let M := 2*(∏ p∈S,p)
  have mp : 0 < M := Nat.mul_pos (by decide) (prod_pos (fun p hp => (pr p hp).1.pos))
  refine ⟨A,M,ao,mp,even_iff_two_dvd.mpr (dvd_mul_right _ _),?_⟩
  intro j n hn ha
  let u := M*j+1
  have uo : Odd u := ⟨(∏p∈S,p)*j,by dsimp [u,M]; ring⟩
  have vals p (hp : p∈S) : p∣2^(A*u)+1 ∧ Odd ((2^(A*u)+1).factorization p) := by
    have pp := (pr p hp).1
    have pn : p≠2 := by have := (pr p hp).2; omega
    have more := uo.nat_add_dvd_pow_add_pow (2^A) 1
    rw [one_pow,←pow_mul] at more
    have pm : p∣M := (dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
    have du : ¬p∣u := by
      intro d
      have d0 : p∣M*j := dvd_mul_of_dvd_left pm _
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right d0).mpr d)
    rw [lift pp pn (info p hp).1 uo,Nat.factorization_eq_zero_of_not_dvd du,add_zero]
    exact ⟨(info p hp).1.trans more,(info p hp).2⟩
  apply (mc ((shared n).filter (fun r => L < r)) ?_).trans (card_le_card inter_subset_right)
  intro p hp r hr step
  have hit := edge hn ha (pr p hp).1 (by have := (pr p hp).2; omega)
    (pr r hr).1 (by have := (pr r hr).2; omega) (vals p hp).1 (vals r hr).1 step (vals p hp).2
  exact hit.elim (fun h => Or.inl (mem_filter.mpr ⟨h,(good p hp).1⟩)) (fun h => Or.inr (mem_filter.mpr ⟨h,(good r hr).1⟩))

theorem progression (k : ℕ) : ∃ A M : ℕ,Odd A ∧ 0 < M ∧ Even M ∧
    ∀ j n : ℕ,Erdos1052.IsUnitaryPerfect n → n.factorization 2=A*(M*j+1) → k ≤ (shared n).card := by
  obtain ⟨A,M,ao,mp,me,all⟩ := large_progression 0 k
  exact ⟨A,M,ao,mp,me,fun j n hn ha => (all j n hn ha).trans (card_le_card (filter_subset _ _))⟩

#print axioms matching
#print axioms adjust
#print axioms large_progression
#print axioms progression
end UnitaryResearch.ConflictProgressions
