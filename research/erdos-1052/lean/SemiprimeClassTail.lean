import SemiprimeOneEnvelope
/-! A reciprocal tail for all realized odd parts at any fixed
number of exceptional bases, with a matching product estimate. -/
namespace UnitaryResearch.SemiprimeClassTail
open Nat Finset UnitaryResearch.CofactorSemiprimeClassification UnitaryResearch.CofactorSemiprimeProgression
open UnitaryResearch.SemiprimeCoreWidth UnitaryResearch.SemiprimePrice UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeOneEnvelope (group)
set_option maxHeartbeats 1700000
def zone (n m : ℕ) :=(classes n).filter (fun c => m  ≤  c ∧ c < 3*m)
theorem span {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (m : ℕ) (mp : 0 < m) :
    (zone n m).card  ≤  (bad n).card :=by
  apply (Finset.card_le_card ?_).trans (distinct hn mp)
  intro c hc
  obtain ⟨mem,lo,hi⟩:=mem_filter.mp hc
  obtain ⟨u,hit,eq⟩:=mem_image.mp mem
  have key : core (u+1)=c :=by simpa [core,oddPart] using eq
  exact mem_image.mpr ⟨u+1,mem_filter.mpr ⟨mem_filter.mpr ⟨(data hn hit).2.2.2.1,key ▸ lo⟩,key ▸ hi⟩,key⟩
theorem sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ) (sub : T⊆classes n)
    (m : ℕ) (mp : 0 < m) (low : ∀c∈T,m ≤ c) :
    (∑c∈T,budget c) ≤ 3*((bad n).card:ℚ)/(4*(m:ℚ)) :=by
  induction T using Finset.strongInductionOn generalizing m with
  | _ T ih =>
    by_cases live : T.Nonempty
    · let x:=T.min' live
      have xm : x∈T :=min'_mem ..
      have xp:=mp.trans_le (low x xm)
      have xq : (0:ℚ)<x :=by exact_mod_cast xp
      let A:=T.filter (fun c => c<3*x)
      let B:=T\A
      have ax : x∈A :=mem_filter.mpr ⟨xm,by omega⟩
      have small : B⊂T :=by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro eq;have xx : x∈B :=eq ▸ xm
        exact (mem_sdiff.mp xx).2 ax
      have inZone : A⊆zone n x :=by
        intro c hc;obtain ⟨ct,hi⟩:=mem_filter.mp hc
        exact mem_filter.mpr ⟨sub ct,min'_le _ _ ct,hi⟩
      have count:=(card_le_card inZone).trans (span hn x xp)
      have up : (∑c∈A,budget c) ≤ ((bad n).card:ℚ)/(2*(x:ℚ)) :=by
        have pt c (hc : c∈A) : budget c  ≤  budget x :=by
          have le : x ≤ c :=min'_le _ _ (mem_filter.mp hc).1
          unfold budget;gcongr
        have s:=sum_le_sum pt;rw [sum_const,nsmul_eq_mul] at s
        have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast count : (A.card:ℚ) ≤ (bad n).card)
          (by unfold budget;positivity : 0 ≤ budget x)
        exact s.trans (le.trans_eq (by unfold budget;ring))
      have floor c (hc : c∈B) : 3*x ≤ c :=by
        obtain ⟨ct,na⟩:=mem_sdiff.mp hc
        by_contra! no;exact na (mem_filter.mpr ⟨ct,no⟩)
      have tail:=ih B small (sdiff_subset.trans sub) (3*x) (by omega) floor
      have part:=sum_sdiff (f:=budget) (show A⊆T from filter_subset ..)
      change (∑c∈B,budget c)+(∑c∈A,budget c)=_ at part
      rw [←part]
      apply (add_le_add tail up).trans
      calc _=3*((bad n).card:ℚ)/(4*(x:ℚ)) :=by push_cast;field_simp;ring
           _ ≤ _ :=by gcongr;exact low x xm
    · rw [not_nonempty_iff_eq_empty.mp live,sum_empty];positivity
theorem price_tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ) (sub : T⊆classes n)
    (m : ℕ) (mp : 0 < m) (low : ∀c∈T,m ≤ c) (k : ℕ) (ct : (bad n).card ≤ k) (room : 3*k<4*m) :
    (∏c∈T,group n c) ≤ 4*(m:ℚ)/(4*(m:ℚ)-3*(k:ℚ)) :=by
  let V:=∏c∈T,(1+budget c)
  have nn : 0 ≤ V :=prod_nonneg (fun c _ => by unfold budget;positivity)
  have qq : (0:ℚ) < m :=by exact_mod_cast mp
  have gap : (0:ℚ)<4*(m:ℚ)-3*(k:ℚ) :=by exact_mod_cast (show 0<(4*(m:ℤ)-3*(k:ℤ)) by omega)
  have s:=sum hn T sub m mp low
  have le : (∑c∈T,budget c) ≤ 3*(k:ℚ)/(4*(m:ℚ)) :=s.trans (by gcongr)
  have p:=product T
  change (1-∑c∈T,budget c)*V ≤ 1 at p
  have raw : (1-3*(k:ℚ)/(4*(m:ℚ)))*V ≤ 1 :=by
    nlinarith only [mul_le_mul_of_nonneg_right le nn,p]
  have cap : V ≤ 4*(m:ℚ)/(4*(m:ℚ)-3*(k:ℚ)) :=by
    apply (le_div_iff₀ gap).mpr
    field_simp at raw;linarith only [raw]
  exact (prod_le_prod (fun c _ => SemiprimeOneEnvelope.nonneg n c)
    (fun c hc => SemiprimeOneEnvelope.basic hn (mp.trans_le (low c hc)))).trans cap
#print axioms span
#print axioms price_tail
end UnitaryResearch.SemiprimeClassTail
