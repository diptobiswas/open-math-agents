import WeightedForest
import WeightedRectangle
/-! A finite list of improved chain weights and exact inequalities verifying them. -/
namespace UnitaryResearch.OddChainRules
open Finset UnitaryResearch.SparseKernel UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.AllNodes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (one_add_le_B B_step B_anti)
set_option synthInstance.maxSize 800
set_option maxHeartbeats 1600000

def keep (z : ℕ) (seven : Bool) (q : ℕ) := decide (Odd q ∧ q≠z ∧
  (if seven then q=7 ∨ ¬7∣q else q≠7))
def W (q : ℕ) : ℚ := 1+1/(q:ℚ)
abbrev Prices := List (ℕ×ℚ)
def beta (T : Prices) (q : ℕ) := (T.lookup q).getD (weight q)

private theorem default_price (T : Prices) {q : ℕ} (miss : q∉T.map Prod.fst) : beta T q=weight q := by
  unfold beta
  have e : T.lookup q=none := by
    induction T with
    | nil => rfl
    | cons x xs ih =>
      have ne : q≠x.1 := fun h => miss (by simp [h])
      have no : q∉xs.map Prod.fst := fun h => miss (by simp [h])
      have be : (q==x.1)=false := by simpa using ne
      simp only [List.lookup,be]
      exact ih no
  simp [e]

def PricesOK (z K : ℕ) (seven : Bool) (T : Prices) : Prop := ∀ c∈T.map Prod.fst,
  W c≤beta T c ∧ beta T c≤weight c ∧
  W c*weight (max K (2*c-1))≤beta T c ∧
  ∀ p∈List.range K,c∣p+1 → 2*c≤p+1 → 7≤p → p%3=1 → keep z seven p=true → IsPrimePow p →
    W c*beta T p≤beta T c
instance (z K : ℕ) (seven : Bool) (T : Prices) : Decidable (PricesOK z K seven T) := by unfold PricesOK; infer_instance

theorem bounds {z K seven T} (ok : PricesOK z K seven T) {q : ℕ} (lo : 7≤q) :
    W q≤beta T q ∧ beta T q≤weight q := by
  by_cases mem : q∈T.map Prod.fst
  · exact ⟨(ok q mem).1,(ok q mem).2.1⟩
  · rw [default_price T mem]
    exact ⟨one_add_le_B (by omega),le_rfl⟩

theorem move {z K seven T} (ok : PricesOK z K seven T) {p c : ℕ} (pc : 7≤p) (cc : 7≤c)
    (res : p%3=1) (test : keep z seven p=true) (pr : IsPrimePow p)
    (div : c∣p+1) (le : 2*c≤p+1) : W c*beta T p≤beta T c := by
  have pos : 0≤W c := by unfold W; positivity
  have cap := (bounds ok pc).2
  by_cases found : c∈T.map Prod.fst
  · by_cases small : p<K
    · exact (ok c found).2.2.2 p (List.mem_range.mpr small) div le pc res test pr
    · have hi : max K (2*c-1)≤p := by omega
      have w := B_anti (a:=max K (2*c-1)) (by omega) hi
      exact (mul_le_mul_of_nonneg_left (cap.trans w) pos).trans (ok c found).2.2.1
  · rw [default_price T found]
    exact (mul_le_mul_of_nonneg_left cap pos).trans (B_step (by omega) le)

theorem accepted {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (out : 3∉shared n) (hz : z∈shared n) {q : ℕ} (mem : q∈withoutThree n) :
    keep z (decide (7∈withoutThree n)) q=true := by
  obtain ⟨_,_,odd,_⟩ := residues hn od out mem
  have hm := mem_of_mem_erase mem
  have zp := mem_of_mem_erase (mem_filter.mp hz).1
  have pr := Nat.prime_of_mem_primeFactors zp
  have neq : q≠z := by
    rintro rfl
    obtain ⟨p,hp,eq⟩ := mem_image.mp hm
    have fp := mem_of_mem_erase hp
    have same : p=q := by simpa [value_min fp,pr.minFac_eq] using congrArg Nat.minFac eq
    have e := twice hn hz
    have large := Nat.pow_le_pow_right pr.pos e
    change q^2≤q^n.factorization q at large
    change p^n.factorization p=q at eq
    rw [same] at eq
    rw [eq,pow_two] at large
    nlinarith [pr.two_le]
  unfold keep
  apply decide_eq_true
  refine ⟨odd,neq,?_⟩
  by_cases seven : 7∈withoutThree n
  · simp only [seven,decide_true,ite_true]
    by_cases eq : q=7
    · exact Or.inl eq
    · exact Or.inr ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mp
        (ComponentModel.coprime (mem_of_mem_erase seven) hm (Ne.symm eq)))
  · simp only [seven,decide_false,ite_false,Bool.false_eq_true]
    exact fun eq => seven (eq ▸ mem)

theorem contradiction {n z K V J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (hi : 9≤n.factorization 2) (only : shared n={z}) (ne : z≠3)
    (seven : Bool) (case7 : decide (7∈withoutThree n)=seven) (T : Prices)
    (ok : PricesOK z K seven T) (gap : SmoothRectangle.loss z V J<1)
    (endcap : (513/512:ℚ)*(4/3)*(∏ q∈(SmoothRectangle.box z V J).filter (fun q => keep z seven q=true),beta T q)*
      (1/(1-SmoothRectangle.loss z V J))<2) : False := by
  have hit : z∈shared n := only ▸ mem_singleton_self z
  have out : 3∉shared n := by simpa [only] using ne.symm
  have zp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hit).1)
  have yes {q} (hq : q∈withoutThree n) : keep z seven q=true := case7 ▸ accepted hn od out hit hq
  obtain ⟨L,sub,term,ub⟩ := WeightedForest.oddForest (beta T) hn od out
    (fun q hq => (bounds ok (residues hn od out hq).1).1)
    (fun p hp c hc div le => move ok (residues hn od out hp).1 (residues hn od out hc).1
      (residues hn od out hp).2.1 (yes hp) (residues hn od out hp).2.2.2 div le)
  have box := WeightedRectangle.bound (beta T) (fun q lo => (show (1:ℚ)≤W q by unfold W; exact le_add_of_nonneg_right (by positivity)).trans (bounds ok lo).1)
    (fun q lo => (bounds ok lo).2) (keep z seven) (V:=V) (J:=J) zp.one_lt (L:=L) (fun q hq => by
      obtain ⟨lo,res,odd,pp⟩ := residues hn od out (sub hq)
      obtain ⟨v,hv⟩ := odd
      have ev : 2∣q+1 := by omega
      refine ⟨lo,res,pp,(q+1).factorization 2,(q+1).factorization z,Nat.prime_two.factorization_pos_of_dvd (by omega) ev,
        PrimeForest.smooth_pair (ne_of_mem_erase (mem_filter.mp hit).1) ?_⟩
      intro r rp nr div
      exact mem_singleton.mp (only ▸ term q hq r rp nr div)) (fun q hq => yes (sub hq)) gap
  have h3 := (mem_sdiff.mp (OddPressure.absent hn od out).1).1
  have e := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase h3)
  have bp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hi
  have ep := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) e
  norm_num at bp ep
  have ba : 1+1/(2:ℚ)^n.factorization 2 ≤ 513/512 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<512) bp]
  have th : 1+1/(3:ℚ)^n.factorization 3 ≤ 4/3 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3) ep]
  have total := mul_le_mul (mul_le_mul ba th (by positivity) (by positivity)) (ub.trans box)
    (show 0≤SparseState.abund (withoutThree n) by unfold SparseState.abund; positivity) (by positivity)
  rw [AllNodes.balance hn h3] at total
  exact endcap.not_ge (by linarith only [total])
#print axioms contradiction
end UnitaryResearch.OddChainRules
