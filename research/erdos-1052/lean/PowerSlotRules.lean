import PowerSlots

/-! Finite certificate rules for a multiplicity budget with an unknown residual set. -/
namespace UnitaryResearch.PowerSlotRules
open Finset UnitaryResearch.SplitModel UnitaryResearch.ComponentModel UnitaryResearch.NumeratorSlots UnitaryResearch.PrimeForest UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le)

def ratio (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1+1/(p:ℚ))

structure State (n : ℕ) (K F : List ℕ) (t : ℕ) (l h : ℚ) : Prop where
  exists_set : ∃ P : Finset ℕ, P⊆nodes n ∧ (∀ q∈P, q.Coprime K.prod) ∧ (∀ q∈P, t≤q) ∧
    Demand P F ∧ l*ratio P<2 ∧ 2≤h*ratio P

theorem heavy {n t K F l h} (st : State n K F t l h) (excess : 2≤l) : False := by
  obtain ⟨P,_,_,_,_,low,_⟩ := st.exists_set
  have one : 1≤ratio P := one_le_prod (fun p _ => by linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
  linarith [le_mul_of_one_le_right (by linarith : 0≤l) one]

private theorem divisor_in_products {F : List ℕ} (fp : ∀ p∈F, Nat.Prime p)
    {d : ℕ} (div : d∣F.prod) : d∈UnitaryResearch.SparseTransitions.products F := by
  induction F generalizing d with
  | nil =>
    have one : d=1 := Nat.dvd_one.mp div
    simp [UnitaryResearch.SparseTransitions.products,one]
  | cons c F ih =>
    have cp := fp c (by simp)
    have rest : ∀ p∈F, Nat.Prime p := fun p hp => fp p (by simp [hp])
    change d∣c*F.prod at div
    by_cases cd : c∣d
    · obtain ⟨w,rfl⟩ := cd
      have dw := Nat.dvd_of_mul_dvd_mul_left cp.pos div
      exact List.mem_append_right _ (List.mem_map.mpr ⟨w,ih rest dw,rfl⟩)
    · exact List.mem_append_left _ (ih rest ((cp.coprime_iff_not_dvd.mpr cd).symm.dvd_of_dvd_mul_left div))

def options (K F : List ℕ) (t H M : ℕ) : List ℕ :=
  (UnitaryResearch.SparseTransitions.nexts F t H M).filter (fun q => decide (q.Coprime K.prod ∧ IsPrimePow q))

private theorem mem_options {q b F K t H M} (fp : ∀ p∈F, Nat.Prime p) (pr : IsPrimePow q)
    (qo : Odd q) (out : q.Coprime K.prod) (dv : q+1∣2^b*List.prod F)
    (floor : t≤q) (ceil : q<H) (cap : H<2^M) : q∈options K F t H M := by
  obtain ⟨v,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1≠0 by omega)
  have dd : d∣F.prod := (Nat.coprime_two_right.mpr odd).pow_right b |>.dvd_of_dvd_mul_left
    ((eq ▸ dvd_mul_left d (2^v)).trans dv)
  have low : 2^v≤q+1 := eq ▸ Nat.le_mul_of_pos_right _ odd.pos
  have vm : v<M := by
    by_contra! big
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have vp : 0<v := by
    by_contra! no
    have zero : v=0 := by omega
    rw [zero,pow_zero,one_mul] at eq
    obtain ⟨i,hi⟩ := qo
    obtain ⟨j,hj⟩ := odd
    omega
  simp only [options,List.mem_filter,decide_eq_true_eq]
  refine ⟨List.mem_flatMap.mpr ⟨d,divisor_in_products fp dd,List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr vm,decide_eq_true ?_⟩,?_⟩⟩,out,pr⟩
  · omega
  · omega

theorem choose {n t K F l h} (hn : Erdos1052.IsUnitaryPerfect n) (st : State n K F t l h)
    (H M : ℕ) (fp : ∀ r∈F, Nat.Prime r) (four : 4≤H) (cap : H<2^M) (hp : 0≤h)
    (gap : h*(weight H^F.length*(((H:ℚ)+1)/(H-3)))<2) :
    ∃ P : Finset ℕ, ∃ q ∈ options K F t H M, q∈P ∧ P⊆nodes n ∧ (∀ s ∈ P, s.Coprime K.prod) ∧
    (∀ s ∈ P, q ≤ s) ∧ Demand P F ∧ l*ratio P<2 ∧ 2≤h*ratio P := by
  classical
  obtain ⟨P,sub,outside,lower,dem,low,high⟩ := st.exists_set
  have found : ∃ q∈P, q<H := by
    by_contra! large
    have up := PowerSlots.tail hn P F sub dem fp H four large
    change ratio P ≤ _ at up
    linarith only [high,gap,mul_le_mul_of_nonneg_left up hp]
  obtain ⟨x,xm,xh⟩ := found
  let q := P.min' ⟨x,xm⟩
  have qm : q∈P := min'_mem _ _
  have least u (hu : u∈P) : q≤u := min'_le _ _ hu
  have qh := (least x xm).trans_lt xh
  have qp := component (SplitModel.subset (sub qm))
  have cop : (q+1).Coprime (∏ p ∈ P,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro u hu
    apply Nat.coprime_of_dvd
    intro r rp d e
    have bd := (PowerSlots.block hn (sub hu) (SplitModel.subset (sub qm)) rp e d).2
    have z := least u hu
    have lo := qp.2.2
    omega
  obtain ⟨b,db⟩ := dem
  have d := cop.dvd_of_dvd_mul_right ((dvd_prod_of_mem (fun p : ℕ => p+1) qm).trans db)
  exact ⟨P,q,mem_options fp qp.2.1 qp.1 (outside q qm) d (lower q qm) qh cap,
    qm,sub,outside,least,⟨b,db⟩,low,high⟩

theorem descend {n t K F l h P q} (qmem : q∈(P : Finset ℕ)) (sub : P⊆nodes n)
    (outside : ∀ s ∈ P, s.Coprime (K : List ℕ).prod) (least : ∀ s ∈ P, q ≤ s) (dem : Demand P F)
    (low : l*ratio P<2) (high : 2≤h*ratio P) (G N : List ℕ) (d : ℕ) (newSlots : N.prod=q*G.prod)
    (use : d∣q+1) (balance : F.prod=d*G.prod) (dp : 0<d) (eqt : t=q+1) :
    State n (q::K) N t (l*(1+1/(q:ℚ))) (h*(1+1/(q:ℚ))) := by
  classical
  let T := P.erase q
  have e : ratio P = (1+1/(q:ℚ))*ratio T := (mul_prod_erase P (fun p : ℕ => 1+1/(p:ℚ)) qmem).symm
  refine ⟨T,fun _ hm => sub (mem_of_mem_erase hm),?_,?_,?_,?_,?_⟩
  · intro u hu
    change u.Coprime (q*K.prod)
    exact (Nat.coprime_mul_iff_right).mpr ⟨ComponentModel.coprime (SplitModel.subset (sub (mem_of_mem_erase hu))) (SplitModel.subset (sub qmem)) (ne_of_mem_erase hu),outside _ (mem_of_mem_erase hu)⟩
  · intro s hs
    have := least s (mem_of_mem_erase hs)
    have := ne_of_mem_erase hs
    omega
  · obtain ⟨b,db⟩ := dem
    refine ⟨b,?_⟩
    rw [←mul_prod_erase P (fun p : ℕ => p+1) qmem,←mul_prod_erase P (fun p : ℕ => p) qmem,balance] at db
    change (q+1)*(∏ p ∈ T,(p+1))∣2^b*(d*G.prod)*(q*∏ p ∈ T,p) at db
    have small := (Nat.mul_dvd_mul use (dvd_refl (∏ p ∈ T,(p+1)))).trans db
    rw [show 2^b*(d*G.prod)*(q*∏ p ∈ T,p)=d*(2^b*(q*G.prod)*∏ p ∈ T,p) by ring] at small
    rw [newSlots]
    exact (Nat.dvd_of_mul_dvd_mul_left dp small)
  · rw [e] at low
    linarith only [low]
  · rw [e] at high
    linarith only [high]

#print axioms choose
#print axioms descend
end UnitaryResearch.PowerSlotRules
