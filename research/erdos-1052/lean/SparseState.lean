import SparseKernel

/-! Arithmetic and transition invariants for a checked sparse-support tree. -/
namespace UnitaryResearch.SparseState
open Finset UnitaryResearch.PrimeForest UnitaryResearch.SparseKernel UnitaryResearch.PrimePowerBranch
open UnitaryResearch.HarmonicPressure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq)
set_option maxHeartbeats 1000000

def sigma : ℚ := 1/10^13
def cutoff : ℕ := 10^12
def correction : ℚ := (1+1/(2:ℚ)^50)*(1/(1-sigma/5))*(1/(1-2*sigma/(1-sigma)))
def abund (A : Finset ℕ) : ℚ := ∏ p ∈ A, (1+1/(p:ℚ))
def partialRatio (A : List ℕ) : ℚ := abund A.toFinset

def TestFamily (n : ℕ) : Prop := Erdos1052.IsUnitaryPerfect n ∧ 50 ≤ n.factorization 2 ∧
  ∑ p ∈ repeatedOdd n, (1:ℚ)/p ≤ sigma

structure State (n : ℕ) (A F : List ℕ) (t : ℕ) : Prop where
  subset : A.toFinset ⊆ simple n
  available : F.toFinset ⊆ A.toFinset
  unused : ∀ q ∈ simple n \ A.toFinset, ∀ c ∈ A.toFinset, c∣q+1 → c∈F.toFinset
  lower : ∀ q ∈ simple n \ A.toFinset, t≤q

theorem start (n : ℕ) : State n [] [] 3 := by
  refine ⟨by simp,by simp,by simp,?_⟩
  intro q hq
  have mem := (mem_filter.mp (mem_sdiff.mp hq).1).1
  have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mem)
  have ne := ne_of_mem_erase mem
  have := pr.two_le
  omega

theorem big_repeat {n p : ℕ} (h : TestFamily n) (hp : p∈repeatedOdd n) : cutoff<p := by
  have single := single_le_sum (f:=fun q : ℕ => (1:ℚ)/q) (fun _ _ => by positivity) hp
  have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have pq : (0:ℚ)<p := by exact_mod_cast pp.pos
  have e := (div_le_iff₀ pq).mp (single.trans h.2.2)
  dsimp [sigma] at e
  by_contra! small
  have ps : (p:ℚ)≤10^12 := by exact_mod_cast small
  linarith

private def repeatsRatio (n : ℕ) : ℚ := ∏ p ∈ repeatedOdd n, (1+1/(p:ℚ)^n.factorization p)

private theorem exact_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {A : Finset ℕ} (sub : A⊆simple n) :
    (1+1/(2:ℚ)^n.factorization 2)*repeatsRatio n*abund A*abund (simple n \ A)=2 := by
  let O := n.primeFactors.erase 2
  have partition : O.filter (fun p => ¬n.factorization p=1)=repeatedOdd n := by
    ext p
    constructor
    · intro hp
      obtain ⟨ho,out⟩ := mem_filter.mp hp
      have pf := mem_of_mem_erase ho
      have pos := fact_pos pf
      exact mem_filter.mpr ⟨pf,ne_of_mem_erase ho,by omega⟩
    · intro hp
      obtain ⟨pf,ne,rep⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,pf⟩,by omega⟩
  have simpleEq : ∏ p ∈ simple n, (1+1/(p:ℚ)^n.factorization p) = abund (simple n) :=
    prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2,pow_one])
  have e := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ O,(1+1/(p:ℚ)^n.factorization p))=2 at e
  rw [←prod_filter_mul_prod_filter_not O (fun p => n.factorization p=1),partition] at e
  change (1+1/(2:ℚ)^n.factorization 2)*((∏ p ∈ simple n,(1+1/(p:ℚ)^n.factorization p))*repeatsRatio n)=2 at e
  rw [simpleEq] at e
  have join : abund (simple n \ A)*abund A = abund (simple n) := prod_sdiff sub
  rw [←join] at e
  linarith only [e]

private theorem repeat_cap {n : ℕ} (h : TestFamily n) : repeatsRatio n ≤ 1/(1-sigma/5) := by
  apply small_weights _ (fun p : ℕ => (1:ℚ)/(p:ℚ)^n.factorization p) (fun p => by positivity) _ _ (by norm_num [sigma])
  have le : ∑ p ∈ repeatedOdd n,(1:ℚ)/(p:ℚ)^n.factorization p ≤ ∑ p ∈ repeatedOdd n,(1/5:ℚ)*(1/(p:ℚ)) := by
    apply sum_le_sum
    intro p hp
    have large := big_repeat h hp
    have pq : (5:ℚ)≤p := by exact_mod_cast (by dsimp [cutoff] at large; omega : 5≤p)
    have pw := pow_le_pow_right₀ (by linarith : (1:ℚ)≤p) (mem_filter.mp hp).2.2
    have ge : (5:ℚ)*p≤(p:ℚ)^n.factorization p := by nlinarith [mul_le_mul_of_nonneg_right pq (by linarith : (0:ℚ)≤p)]
    exact (one_div_le_one_div_of_le (by positivity) ge).trans_eq (by ring)
  rw [←Finset.mul_sum] at le
  linarith [h.2.2]

theorem too_heavy {n : ℕ} (h : TestFamily n) {A F : List ℕ} {t : ℕ} (st : State n A F t)
    (heavy : 2 ≤ partialRatio A) : False := by
  have one (S : Finset ℕ) : 1 ≤ abund S := Finset.one_le_prod (fun p _ => by linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
  have rr : 1 ≤ repeatsRatio n := Finset.one_le_prod (fun p _ => by linarith [show (0:ℚ)≤1/(p:ℚ)^n.factorization p by positivity])
  have pos : (1:ℚ)<1+1/(2:ℚ)^n.factorization 2 := by linarith [show (0:ℚ)<1/(2:ℚ)^n.factorization 2 by positivity]
  have eq := exact_ratio h.1 st.subset
  change 2≤abund A.toFinset at heavy
  have pre : 1 < (1+1/(2:ℚ)^n.factorization 2)*repeatsRatio n :=
    pos.trans_le (le_mul_of_one_le_right (by positivity) rr)
  have hi : 2 < (1+1/(2:ℚ)^n.factorization 2)*repeatsRatio n*abund A.toFinset := by
    nlinarith only [pre, mul_nonneg (sub_nonneg.mpr heavy) (le_trans (by norm_num) pre.le)]
  have positive : 0≤(1+1/(2:ℚ)^n.factorization 2)*repeatsRatio n*abund A.toFinset := by linarith only [hi]
  have contradiction := hi.trans_le (le_mul_of_one_le_right positive (one (simple n \ A.toFinset)))
  rw [eq] at contradiction
  exact (lt_irrefl _) contradiction

def ceiling (A F : List ℕ) (H : ℕ) : ℚ :=
  correction * partialRatio A * weight H ^ F.toFinset.card * (((H:ℚ)+1)/(H-3))

theorem next_prime {n : ℕ} (h : TestFamily n) {A F : List ℕ} {t : ℕ} (st : State n A F t)
    (H : ℕ) (four : 4≤H) (gap : ceiling A F H < 2) :
    ∃ q ∈ simple n \ A.toFinset, q<H ∧ ∀ u ∈ simple n \ A.toFinset, q≤u := by
  classical
  have some : ∃ q ∈ simple n \ A.toFinset, q<H := by
    by_contra! all
    have tail := above_prefix h.1 A.toFinset F.toFinset st.subset st.available st.unused sigma
      (2*sigma/(1-sigma)) (by norm_num [sigma]) (by norm_num [sigma]) le_rfl (by norm_num [sigma]) h.2.2 H four all
    have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/(2:ℚ)^50 := by
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) h.2.1)) _
    have whole := exact_ratio h.1 st.subset
    have ab0 : 0 ≤ abund A.toFinset := by dsimp [abund]; positivity
    have ta0 : 0 ≤ abund (simple n \ A.toFinset) := by dsimp [abund]; positivity
    change abund (simple n \ A.toFinset) ≤ _ at tail
    have b := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul bin (repeat_cap h) (by dsimp [repeatsRatio]; positivity) (by positivity)) ab0) tail ta0 (by
      dsimp [sigma,abund]; positivity)
    rw [whole] at b
    dsimp only [ceiling,partialRatio,correction] at gap
    linarith only [gap,b]
  obtain ⟨p,mem,lt⟩ := some
  let T := simple n \ A.toFinset
  have ne : T.Nonempty := ⟨p,mem⟩
  exact ⟨T.min' ne,min'_mem _ _,(min'_le _ _ mem).trans_lt lt,fun u hu => min'_le _ _ hu⟩

#print axioms too_heavy
#print axioms next_prime
end UnitaryResearch.SparseState
