import ResidualForest
import HarmonicPressure

/-! Bounds on all chains above a finite prefix of known simple primes.
These are the analytic rules behind the sparse-support certificate. -/
namespace UnitaryResearch.SparseKernel
open Finset UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch
open UnitaryResearch.ResidualForest UnitaryResearch.SmoothMass UnitaryResearch.ForestGeometry
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (tail_bound B_anti)
set_option maxHeartbeats 1000000

def weight (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

theorem no_collision {n c q u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cS : c∈simple n) (qS : q∈simple n) (uS : u∈simple n)
    (qd : c∣q+1) (ud : c∣u+1) : q=u := by
  by_contra different
  have cm := (mem_filter.mp cS).1
  have cap := UnitaryResearch.SieveConstraints.capacity hn
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase cm)) (ne_of_mem_erase cm)
  rw [(mem_filter.mp cS).2] at cap
  have sub : ({q,u}:Finset ℕ) ⊆ n.primeFactors.filter (fun p => n.factorization p=1 ∧ c∣p+1) := by
    intro p hp
    rcases mem_insert.mp hp with eq|h
    · rw [eq]; exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp qS).1,(mem_filter.mp qS).2,qd⟩
    · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp uS).1,(mem_filter.mp uS).2,ud⟩
  have le := card_le_card sub
  rw [card_pair different] at le
  omega

theorem binary_tail {L : Finset ℕ} {t : ℕ} (big : 4≤t)
    (H : ∀ q ∈ L, t≤q ∧ ∃ v : ℕ, q+1=2^v) :
    ∏ q ∈ L, weight q ≤ ((t:ℚ)+1)/(t-3) := by
  refine tail_bound _ L t rfl big (fun q hq => (H q hq).1) ?_
  intro q hq u hu lt
  obtain ⟨i,ei⟩ := (H q hq).2
  obtain ⟨j,ej⟩ := (H u hu).2
  have ij : i<j := by
    by_contra! no
    have e := Nat.pow_le_pow_right (by decide : 0<2) no
    omega
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
  rw [pow_succ] at b
  omega

theorem above_prefix {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (A F : Finset ℕ)
    (asub : A ⊆ simple n) (fsub : F ⊆ A)
    (free : ∀ q ∈ simple n \ A, ∀ c ∈ A, c∣q+1 → c∈F)
    (s m : ℚ) (s0 : 0 ≤ s) (s1 : s < 1) (sm : 2*s/(1-s) ≤ m) (m1 : m < 1)
    (budget : ∑ p ∈ repeatedOdd n, (1:ℚ)/p ≤ s)
    (t : ℕ) (tb : 4≤t) (lower : ∀ q ∈ simple n \ A, t≤q) :
    ∏ q ∈ simple n \ A, (1+1/(q:ℚ)) ≤
      (weight t)^F.card * (((t:ℚ)+1)/(t-3)) * (1/(1-m)) := by
  classical
  let R := repeatedOdd n
  obtain ⟨L,sub,closed,paths⟩ := after_prefix hn A
  let small (q : ℕ) := ∃ c ∈ F, c∣q+1
  let uses (q : ℕ) := ∃ c ∈ R, c∣q+1
  let U := L.filter small
  let V := L.filter (fun q => ¬small q)
  let X := V.filter uses
  let Y := V.filter (fun q => ¬uses q)
  have mem q (hq : q∈L) := mem_sdiff.mp (sub hq)
  have tpos : (4:ℚ)≤t := by exact_mod_cast tb
  have qprime q (hq : q∈L) :=
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem q hq).1).1)
  have qbig q (hq : q∈L) := lower q (sub hq)
  have wp q (hq : q∈L) : 0 ≤ weight q := by
    have b : (t:ℚ)≤q := by exact_mod_cast qbig q hq
    exact div_nonneg (by linarith) (by linarith)
  have boundU : ∏ q ∈ U, weight q ≤ (weight t)^F.card := by
    let choose q := if h : small q then h.choose else 0
    have spec q (hq : q∈U) : choose q ∈ F ∧ choose q ∣ q+1 := by
      have h := (mem_filter.mp hq).2
      simpa only [choose,dif_pos h] using h.choose_spec
    have card : U.card ≤ F.card := by
      apply card_le_card_of_injOn choose (fun q hq => (spec q hq).1)
      intro q hq u hu eq
      exact no_collision hn (asub (fsub (spec q hq).1))
        (mem q (mem_filter.mp hq).1).1 (mem u (mem_filter.mp hu).1).1
        (spec q hq).2 (eq ▸ (spec u hu).2)
    calc ∏ q ∈ U, weight q ≤ ∏ _q ∈ U, weight t :=
            prod_le_prod (fun q hq => wp q (mem_filter.mp hq).1)
              (fun q hq => B_anti (by omega) (qbig q (mem_filter.mp hq).1))
         _ ≤ _ := by
           rw [prod_const]
           apply pow_le_pow_right₀ _ card
           dsimp [weight]; apply (one_le_div (by linarith)).mpr; linarith
  have smooth q (hq : q∈V) (c : ℕ) (pr : c.Prime) (ne : c≠2) (d : c∣q+1) : c∈R := by
    obtain ⟨l,out⟩ := mem_filter.mp hq
    rcases mem_union.mp (closed q l c pr ne d) with hr|ha
    · exact hr
    · exact (out ⟨c,free q (sub l) c ha d,d⟩).elim
  have boundY : ∏ q ∈ Y, weight q ≤ ((t:ℚ)+1)/(t-3) := by
    apply binary_tail tb
    intro q hq
    obtain ⟨v,out⟩ := mem_filter.mp hq
    refine ⟨qbig q (mem_filter.mp v).1,(q+1).factorization 2,lone_two (by omega) ?_⟩
    intro c pr d
    by_contra ne
    exact out ⟨c,smooth q v c pr ne d,d⟩
  let N := L.sup id+1
  have mapped : X.image (fun q => q+1) ⊆ mixed R (evenSmooth R N) := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨v,used⟩ := mem_filter.mp hq
    have l := (mem_filter.mp v).1
    have cap : q≤L.sup id := le_sup (f:=id) l
    have big := qbig q l
    have ev : 2∣q+1 := by rcases (qprime q l).eq_two_or_odd with e|o <;> omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [N]; omega⟩,ev,
      fun c hc ne => smooth q v c (Nat.prime_of_mem_primeFactors hc) ne (Nat.dvd_of_mem_primeFactors hc)⟩,used⟩
  have mass := (mixed_bound_general R N (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩) s s0 s1 budget).trans sm
  have boundX : ∏ q ∈ X, weight q ≤ 1/(1-m) := by
    apply union_product (fun q hq => by have := qbig q (mem_filter.mp (mem_filter.mp hq).1).1; omega) _ _ m1
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (2:ℚ)/d) mapped (fun _ _ _ => by positivity)
    rw [sum_image (by intro x _ y _ e; change x+1=y+1 at e; omega)] at le
    simpa only [Nat.cast_add,Nat.cast_one] using le.trans mass
  apply paths.trans
  change ∏ q ∈ L, weight q ≤ _
  rw [←prod_filter_mul_prod_filter_not L small]
  change (∏ q ∈ U, weight q)*(∏ q ∈ V, weight q) ≤ _
  rw [←prod_filter_mul_prod_filter_not V uses]
  change (∏ q ∈ U, weight q)*((∏ q ∈ X, weight q)*(∏ q ∈ Y, weight q)) ≤ _
  rw [mul_comm (∏ q ∈ X, weight q),←mul_assoc]
  have wt : 0 ≤ weight t := div_nonneg (by linarith) (by linarith)
  apply mul_le_mul (mul_le_mul boundU boundY (prod_nonneg fun q hq => wp q (mem_filter.mp (mem_filter.mp hq).1).1) (pow_nonneg wt _)) boundX
    (prod_nonneg fun q hq => wp q (mem_filter.mp (mem_filter.mp hq).1).1)
    (mul_nonneg (pow_nonneg wt _) (div_nonneg (by linarith) (by linarith)))

#print axioms above_prefix
end UnitaryResearch.SparseKernel
