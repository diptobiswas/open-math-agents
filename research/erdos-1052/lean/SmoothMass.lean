import ForestGeometry

/-! A finite reciprocal-sum bound for smooth even numbers that uses no bound on the
number or the size of their allowed odd prime factors. -/
namespace UnitaryResearch.SmoothMass
open Finset
set_option maxHeartbeats 1000000

theorem lone_two {d : ℕ} (pos : 0<d) (all : ∀ p, Nat.Prime p → p∣d → p=2) :
    d=2^d.factorization 2 := by
  have sub : d.primeFactors ⊆ {2} := fun p hp => mem_singleton.mpr
    (all p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have eq := prod_subset (f:=fun p => p^d.factorization p) sub (by
    intro p _ out
    rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at out
    simp [out])
  rwa [prod_singleton, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self pos.ne'] at eq

private theorem ray (L : Finset ℕ) (h : ∀ d ∈ L, 2∣d ∧ 0<d ∧ d=2^d.factorization 2) :
    ∑ d ∈ L, (2:ℚ)/d ≤ 2 := by
  classical
  let e (d : ℕ) := d.factorization 2-1
  have spec d (hd : d ∈ L) : d=2^(e d+1) := by
    obtain ⟨div,pos,eq⟩ := h d hd
    have hp := Nat.prime_two.factorization_pos_of_dvd pos.ne' div
    dsimp [e]; rwa [Nat.sub_add_cancel hp]
  have inj : Set.InjOn e (L:Set ℕ) := by
    intro a ha b hb eq
    calc a = 2^(e a+1) := spec a ha
         _ = 2^(e b+1) := by rw [eq]
         _ = b := (spec b hb).symm
  let K := L.sup e + 1
  have sub : L.image e ⊆ range K := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hd))
  have eval : ∑ i ∈ range K, (1/2:ℚ)^i ≤ 2 := by
    have eq (k : ℕ) : (∑ i ∈ range k, (1/2:ℚ)^i) = 2-2*(1/2:ℚ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
    rw [eq]
    linarith [pow_nonneg (by norm_num : (0:ℚ)≤1/2) K]
  refine le_trans ?_ eval
  calc
    ∑ d ∈ L, (2:ℚ)/d = ∑ i ∈ L.image e, (1/2:ℚ)^i := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d hd
      have ed : (d:ℚ)=(2:ℚ)^(e d+1) := by exact_mod_cast spec d hd
      rw [ed,pow_succ,div_pow,one_pow]
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

def evenSmooth (R : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun d => 2∣d ∧ ∀ p ∈ d.primeFactors, p≠2 → p∈R)

def mixed (R : Finset ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun d => ∃ p ∈ R, p∣d)

theorem mixed_bound_general (R : Finset ℕ) (N : ℕ) (hR : ∀ p ∈ R, Nat.Prime p ∧ p≠2)
    (s : ℚ) (s0 : 0 ≤ s) (s1 : s < 1) (budget : ∑ p ∈ R, (1:ℚ)/p ≤ s) :
    ∑ d ∈ mixed R (evenSmooth R N), (2:ℚ)/d ≤ 2*s/(1-s) := by
  classical
  let T := evenSmooth R N
  let U := mixed R T
  let V := T.filter (fun d => ¬∃ p ∈ R, p∣d)
  let w (d : ℕ) : ℚ := 2/d
  have props d (hd : d∈T) : (1≤d ∧ d≤N) ∧ 2∣d ∧ ∀ p ∈ d.primeFactors, p≠2 → p∈R := by
    have ⟨s,t⟩ := mem_filter.mp hd
    exact ⟨mem_Icc.mp s,t⟩
  have pure : ∑ d ∈ V, w d ≤ 2 := by
    apply ray
    intro d hd
    obtain ⟨ht,out⟩ := mem_filter.mp hd
    obtain ⟨⟨pos,_⟩,even,all⟩ := props d ht
    refine ⟨even,pos,lone_two pos (fun p hp div => ?_)⟩
    by_contra ne
    exact out ⟨p,all p (Nat.mem_primeFactors.mpr ⟨hp,div,by omega⟩) ne,div⟩
  let r (d : ℕ) := if H : ∃ p ∈ R, p∣d then H.choose else 1
  let key (d : ℕ) := (r d,d/r d)
  have rprop d (hd : d∈U) : r d ∈ R ∧ r d ∣ d := by
    have H := (mem_filter.mp hd).2
    simpa only [r,dif_pos H] using H.choose_spec
  have reconstruct d (hd : d∈U) : (key d).1*(key d).2=d :=
    Nat.mul_div_cancel' (rprop d hd).2
  have inj : Set.InjOn key (U:Set ℕ) := by
    intro d hd u hu eq
    rw [←reconstruct d hd,eq,reconstruct u hu]
  have sub : U.image key ⊆ R ×ˢ T := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hr,dvd⟩ := rprop d hd
    obtain ⟨hp,ne⟩ := hR _ hr
    obtain ⟨⟨pos,le⟩,even,all⟩ := props d (mem_filter.mp hd).1
    have eq := reconstruct d hd
    change r d * (d/r d)=d at eq
    have dd : d/r d ∣ d := ⟨r d, by rw [Nat.mul_comm,eq]⟩
    have ev : 2∣d/r d := by
      rw [←eq] at even
      exact (Nat.prime_two.dvd_mul.mp even).resolve_left
        (fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
    have pos' := Nat.div_pos (Nat.le_of_dvd pos dvd) hp.pos
    exact mem_product.mpr ⟨hr,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos',(Nat.div_le_self _ _).trans le⟩,ev,by
      intro p hpf pn
      exact all p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf,
        (Nat.dvd_of_mem_primeFactors hpf).trans dd,by omega⟩) pn⟩⟩
  have cross : (∑ d ∈ U, w d) ≤ (∑ p ∈ R, (1:ℚ)/p)*(∑ d ∈ T, w d) := by
    calc
      (∑ d ∈ U, w d) = ∑ t ∈ U.image key, ((1:ℚ)/t.1)*w t.2 := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro d hd
        have eq : ((key d).1:ℚ)*(key d).2=d := by exact_mod_cast reconstruct d hd
        dsimp only [w]; rw [←eq]; ring
      _ ≤ ∑ t ∈ R ×ˢ T, ((1:ℚ)/t.1)*w t.2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [w]; positivity)
      _ = _ := by rw [sum_product,Finset.sum_mul]; simp only [Finset.mul_sum]
  have total : (∑ d ∈ U,w d) + (∑ d ∈ V,w d) = ∑ d ∈ T,w d :=
    sum_filter_add_sum_filter_not T (fun d => ∃ p ∈ R, p∣d) w
  have nonneg : 0 ≤ ∑ d ∈ T, w d := sum_nonneg fun d _ => by dsimp [w]; positivity
  have le := cross.trans (mul_le_mul_of_nonneg_right budget nonneg)
  change (∑ d ∈ U, w d) ≤ _
  apply (le_div_iff₀ (by linarith)).mpr
  rw [←total] at le
  nlinarith [mul_le_mul_of_nonneg_left pure s0]

theorem mixed_bound (R : Finset ℕ) (N : ℕ) (hR : ∀ p ∈ R, Nat.Prime p ∧ p≠2)
    (budget : ∑ p ∈ R, (1:ℚ)/p ≤ 1/9) :
    ∑ d ∈ mixed R (evenSmooth R N), (2:ℚ)/d ≤ 1/4 :=
  (mixed_bound_general R N hR _ (by norm_num) (by norm_num) budget).trans (by norm_num)

#print axioms mixed_bound_general
#print axioms mixed_bound
end UnitaryResearch.SmoothMass
