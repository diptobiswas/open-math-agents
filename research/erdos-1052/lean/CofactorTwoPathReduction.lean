import SemiprimeActualTrace
import SemiprimePathLimits
import SemiprimeIntegerPath
import SemiprimeSmallRootTable
/-! End-to-end classification with two arbitrarily large exceptional
odd bases above five. The numerical path and support tables are checked
by the pinned Lean kernel. -/
namespace UnitaryResearch.CofactorTwoPathReduction
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeRootPath (rest side)
open UnitaryResearch.SemiprimePathBalance (edges)
open UnitaryResearch.SemiprimePathChecker (viable)
open UnitaryResearch.SemiprimePathTable (Inside Row limit target)
open UnitaryResearch.SemiprimeSmallRootCertificate (weak predecessor)
open UnitaryResearch.SemiprimeActualTrace (Edge)
open UnitaryResearch.CofactorOneExceptionalShift (Four)
set_option maxHeartbeats 1700000

variable (tab : ∀ {s p}, Inside s p → Row s p)

include tab
theorem back {n p q : ℕ} {s : Bool} (edge : Edge n p q) (vi : viable q=true)
    (inside : Inside s q) : Inside s p :=by
  have op:=(mem_sdiff.mp edge.1).1
  have po:=(mem_sdiff.mp op).1
  have pf:=mem_of_mem_erase po
  have xx : 2*q-1=X n p :=by have :=(routing po).2;have :=edge.2;omega
  have pr : predecessor q=p :=by unfold predecessor;rw [xx,value_min pf]
  have w : weak q=true :=by
    unfold weak;apply decide_eq_true;rw [xx,pr]
    by_cases e : n.factorization p=1
    · left;simp [X,e]
    · right;exact pow_dvd_pow p (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pf;omega)
  have v:=(tab inside vi).2 w
  rw [pr] at v
  exact v.resolve_left (by have :=(SemiprimeTwoSmallFactors.info op).1;omega)

theorem first {n p s} (Q : List ℕ) (valid : ∀r∈p::Q,viable r=true)
    (ch : (p::Q).IsChain (Edge n)) (hit : ∃r∈p::Q,Inside s r) : Inside s p :=by
  induction Q generalizing p with
  | nil => simpa using hit
  | cons q Q ih =>
    obtain ⟨r,rm,ri⟩:=hit
    rcases List.mem_cons.mp rm with rfl|later
    · exact ri
    · exact back tab (List.rel_of_isChain_cons_cons ch) (valid q (by simp))
        (ih (fun z hz => valid z (List.mem_cons_of_mem _ hz)) ch.tail ⟨r,later,ri⟩)

omit tab in
theorem near {n : ℕ} {s : Bool} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (Q : List ℕ) (rcv : SemiprimePathTail.Recipients n Q) (low : (699/700)*target s≤edges Q) :
    ∃q∈Q,q≤limit s :=by
  by_contra! miss
  cases s with
  | false =>
    have hi q (hq : q∈Q) : 2^8≤q-1 :=by have :=miss q hq;change 256<q at this;omega
    have f:=SemiprimePathTail.floor_mass hn two rcv 8 hi
    norm_num [target] at low f;linarith only [low,f]
  | true =>
    have hi q (hq : q∈Q) : 2^11≤q-1 :=by have :=miss q hq;change 2048<q at this;omega
    have f:=SemiprimePathTail.floor_mass hn two rcv 11 hi
    norm_num [target] at low f;linarith only [low,f]

theorem large_impossible {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) (bm : b∈bad n) (big : 1000<b) : False :=by
  obtain ⟨L,nd,cover,ch,lo,hi⟩:=SemiprimePathBalance.balance hn two high bm big
  have out : b∉L :=fun h => (List.nodup_append.mp nd).2.2 b h b (by simp) rfl
  have live:=SemiprimeRootPath.live hn two high bm big
  have all {r : ℕ} (mem : r∈L++[b]) : r∈rest n :=cover ▸ List.mem_toFinset.mpr mem
  have strong:=SemiprimeActualTrace.liftChain L (fun r hr =>
    (live.2 r (all (List.mem_append_left _ hr)) (fun e => out (e ▸ hr))).1) ch
  have valid r (mem : r∈L++[b]) : viable r=true :=by
    have vv:=mem_sdiff.mp (all mem)
    have pg:=(SemiprimeTwoSmallFactors.info vv.1).1
    have pr:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp vv.1).1)
    have seven : 7∈side n :=by unfold side;split <;> simp
    exact decide_eq_true ⟨by omega,fun e => vv.2 (e ▸ seven),pr⟩
  let s:=decide (n.factorization 13=1)
  have targetEq : SemiprimePathBalance.target n=target s :=by
    by_cases e : n.factorization 13=1 <;> simp [SemiprimePathBalance.target,s,target,e]
  rw [targetEq] at lo hi
  cases eq : L++[b] with
  | nil => simp at eq
  | cons p Q =>
    rw [eq] at nd strong valid lo hi
    change _≤edges Q at lo;change edges Q<_ at hi
    have rcv:=SemiprimeActualTrace.received Q (List.nodup_cons.mp nd).2
      (fun z hz => valid z (List.mem_cons_of_mem _ hz)) strong
    obtain ⟨q,qm,bound⟩:=near hn two Q rcv lo
    have start:=first tab Q valid strong ⟨q,List.mem_cons_of_mem _ qm,Or.inl bound⟩
    have ok:=(tab start (valid p (by simp))).1
    have actual:=SemiprimeActualTrace.feasible hn two Q nd valid strong (g:=1) (by norm_num)
      (by simpa using lo) (by simpa using hi)
    have dp : 0<SemiprimePathTable.denominator s :=by cases s <;> decide
    have tt : (SemiprimePathTable.numerator s:ℚ)/(SemiprimePathTable.denominator s:ℚ)=target s :=by cases s <;> rfl
    have no:=SemiprimeIntegerPath.sound dp 5 p 1 1 (by decide) ok
    rw [tt] at no
    exact no (by simpa using actual)

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2) : Four n :=by
  by_cases high : 12≤n.factorization 2
  · by_cases cap : Cap n 1000
    · exact SemiprimeSmallRootTable.bounded hn two cap
    unfold Cap at cap;push Not at cap
    obtain ⟨b,op,big,miss⟩:=cap
    exact (large_impossible tab hn two high (mem_filter.mpr ⟨op,miss⟩) big).elim
  · exact CofactorOneExceptionalShift.small hn (by omega)

theorem iff {n : ℕ} : (Erdos1052.IsUnitaryPerfect n ∧ (bad n).card≤2) ↔ Four n :=by
  constructor
  · rintro ⟨hn,two⟩;exact classify tab hn two
  · intro four;obtain ⟨hn,one⟩:=CofactorOneExceptionalShift.iff.mpr four;exact ⟨hn,by omega⟩
#print axioms iff
#print axioms classify
end UnitaryResearch.CofactorTwoPathReduction
