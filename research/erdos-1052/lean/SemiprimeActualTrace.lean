import SemiprimePathChecker
import SemiprimePathTail

/-! An actual large-exception path satisfies every condition of the
finite path checker, including every remaining-product cutoff. -/
namespace UnitaryResearch.SemiprimeActualTrace
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers UnitaryResearch.SemiprimePathBalance
open UnitaryResearch.SemiprimePathTail UnitaryResearch.SemiprimePathChecker
set_option maxHeartbeats 1700000

def Edge (n p q : ℕ) :=p∈good n ∧ Half n p=q

theorem liftChain {n b : ℕ} (L : List ℕ) (goodL : ∀p∈L,p∈good n)
    (ch : (L++[b]).IsChain (fun p q => Half n p=q)) : (L++[b]).IsChain (Edge n) :=by
  induction L with
  | nil => simp
  | cons p L ih =>
    cases L with
    | nil => exact List.isChain_cons_cons.mpr ⟨⟨goodL p (by simp),List.rel_of_isChain_cons_cons (R:=fun p q => Half n p=q) ch⟩,by simp⟩
    | cons q Q => exact List.isChain_cons_cons.mpr ⟨⟨goodL p (by simp),List.rel_of_isChain_cons_cons (R:=fun p q => Half n p=q) ch⟩,
        ih (fun z hz => goodL z (List.mem_cons_of_mem _ hz)) ch.tail⟩

theorem received {n p : ℕ} (Q : List ℕ) (nd : Q.Nodup)
    (valid : ∀q∈Q,viable q=true) (ch : (p::Q).IsChain (Edge n)) : Recipients n Q :=by
  refine ⟨nd,?_,fun q hq => (of_decide_eq_true (valid q hq)).1⟩
  intro q hq
  induction Q generalizing p q with
  | nil => simp at hq
  | cons r R ih =>
    have edge:=List.rel_of_isChain_cons_cons ch
    rcases List.mem_cons.mp hq with rfl|mem
    · exact mem_image.mpr ⟨p,edge.1,by unfold key;rw [edge.2]⟩
    · exact ih (List.nodup_cons.mp nd).2 (fun z hz => valid z (List.mem_cons_of_mem _ hz)) ch.tail q mem

theorem increasing {n p : ℕ} (Q : List ℕ) (ch : (p::Q).IsChain (Edge n)) :
    ∀r∈p::Q,core p≤core r :=by
  induction Q generalizing p with
  | nil => simp
  | cons q Q ih =>
    have edge:=List.rel_of_isChain_cons_cons ch
    have op:=(mem_sdiff.mp edge.1).1
    have d:=CofactorSemiprimeProgression.grow op
    rw [edge.2] at d
    have pf : 2≤q :=by have :=(routing (mem_sdiff.mp op).1).1;rw [edge.2] at this;exact this
    have le:=Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : q-1≠0)) d
    intro r h;rcases List.mem_cons.mp h with rfl|h
    · rfl
    · exact le.trans (ih ch.tail r h)

theorem plentiful (Q : List ℕ) : 1≤edges Q :=by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    change 1≤contribution q*edges Q
    have h : 1≤contribution q :=by unfold contribution SemiprimePrice.price;exact le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le h ih

theorem feasible {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (Q : List ℕ) (nd : (p::Q).Nodup) (valid : ∀r∈p::Q,viable r=true)
    (ch : (p::Q).IsChain (Edge n)) {lo hi g : ℚ} (gn : 0≤g)
    (lb : lo≤g*edges Q) (ub : g*edges Q<hi) : Feasible lo hi p g :=by
  induction Q generalizing p g with
  | nil => exact Feasible.finish _ _ (by simpa [edges] using lb) (by simpa [edges] using ub)
  | cons q Q ih =>
    have ed:=List.rel_of_isChain_cons_cons ch
    have ver p' (h : p'∈q::Q) : viable p'=true :=valid p' (List.mem_cons_of_mem _ h)
    have vp:=of_decide_eq_true (valid p (by simp))
    have pq:=vp.2.2
    have op:=(mem_sdiff.mp ed.1).1
    have po:=(mem_sdiff.mp op).1
    have pf:=mem_of_mem_erase po
    have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf
    have row:=(routing po).2
    change 1+p^n.factorization p=2*Half n p at row
    rw [ed.2] at row
    have qp:=(of_decide_eq_true (ver q (by simp))).2.2
    have odd:=pq.odd_of_ne_two (by have :=vp.1;omega)
    obtain ⟨j,ej⟩:=SemiprimeUnitaryGrowth.exponent (by have :=vp.1;omega) odd ep qp row
    have jumpEq : jump p j=q :=by unfold jump;rw [←ej,row];omega
    have nn : 0≤contribution q :=by unfold contribution SemiprimePrice.price;positivity
    have lc : lo≤(g*contribution q)*edges Q :=by simpa only [edges,List.map_cons,List.prod_cons,mul_assoc] using lb
    have uc : (g*contribution q)*edges Q<hi :=by simpa only [edges,List.map_cons,List.prod_cons,mul_assoc] using ub
    refine Feasible.more p g j vp.1 odd (jumpEq ▸ ver q (by simp))
      ((le_mul_of_one_le_right gn (plentiful _)).trans_lt ub) ?_ ?_
    · rw [jumpEq]
      intro gap
      have rcv:=received (q::Q) (List.nodup_cons.mp nd).2 ver ch
      have cap:=core_tail hn two rcv (core q) gap (increasing Q ch.tail)
      have pos : (0:ℚ)<4*(core q:ℚ)-6 :=by exact_mod_cast (show (0:ℤ)<4*(core q:ℤ)-6 by omega)
      have mul:=(le_div_iff₀ pos).mp cap
      exact (mul_le_mul_of_nonneg_right lb pos.le).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left mul gn)
    · unfold SemiprimePathChecker.price;rw [jumpEq]
      exact ih (List.nodup_cons.mp nd).2 ver ch.tail (mul_nonneg gn nn) lc uc
#print axioms feasible
end UnitaryResearch.SemiprimeActualTrace
