import SplitModel

/-! The binary exponent and the prime powers with several suppliers determine
the entire unitary perfect number. Every missing odd set receives a prime
factor from its complement, so exact powers propagate from these data. -/
namespace UnitaryResearch.UnitaryClosure
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.CutBalance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 2500000

theorem incoming {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (sub : T⊆O n) (live : T.Nonempty) :
    ∃ r∈T,∃ p∈n.primeFactors\T,r∣1+X n p := by
  have cut := CutBalance.cut hn sub (h:=0) (by simp)
  have card := cardinal hn sub
  have ct := Finset.card_pos.mpr live
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ T.card by omega)
  have hi : 1 < inflow n T := by norm_num at le; omega
  let r := (inflow n T).minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have dv : r∣inflow n T := Nat.minFac_dvd _
  obtain ⟨q,hq,rd⟩ := (pr.prime.dvd_finsetProd_iff _).mp (dv.trans cut.1)
  have qp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (sub hq))
  have eq : r=q := (Nat.prime_dvd_prime_iff_eq pr qp).mp (pr.dvd_of_dvd_pow rd)
  obtain ⟨p,hp,dp⟩ := (pr.prime.dvd_finsetProd_iff _).mp (dv.trans cut.2.1)
  exact ⟨r,eq ▸ hq,p,hp,dp⟩

theorem local_fact {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pf : p∈n.primeFactors)
    (pr : r.Prime) (n2 : r≠2) (d : r∣1+X n p) (out : r∉shared n) :
    n.factorization r=(1+X n p).factorization r := by
  have hit := (pr.dvd_mul.mp (d.trans (SieveConstraints.shifted_component_dvd hn pf))).resolve_left
    (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv))
  have rc : r∈clean n := mem_sdiff.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pr,hit,hn.2.ne'⟩⟩,out⟩
  have eq := congrArg (fun v : ℕ => v.factorization r) (UnitaryResearch.unitary_product hn)
  change (∏ u∈n.primeFactors,(1+X n u)).factorization r=(2*n).factorization r at eq
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)),zero_add] at eq
  rw [←eq]
  exact sum_eq_single_of_mem p pf (fun u hu ne => Nat.factorization_eq_zero_of_not_dvd
    (fun du => ne (one rc hu pf du d)))

theorem forced_all {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Erdos1052.IsUnitaryPerfect m)
    (binary : n.factorization 2=m.factorization 2)
    (known : ∀ r∈O n,r∈shared n ∨ r∈shared m → n.factorization r=m.factorization r) :
    ∀ r∈n.primeFactors,n.factorization r=m.factorization r := by
  let T := (O n).filter (fun p => n.factorization p≠m.factorization p)
  have empty : ¬T.Nonempty := by
    intro live
    obtain ⟨r,hr,p,hp,div⟩ := incoming hn (T:=T) (filter_subset _ _) live
    obtain ⟨ro,diff⟩ := mem_filter.mp hr
    obtain ⟨pf,out⟩ := mem_sdiff.mp hp
    have pe : n.factorization p=m.factorization p := by
      by_cases two : p=2
      · exact two ▸ binary
      · by_contra bad
        exact out (mem_filter.mpr ⟨mem_erase.mpr ⟨two,pf⟩,bad⟩)
    have val : X n p=X m p := by simp only [X,pe]
    have pm : p∈m.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,←pe]
      have := fact_pos pf
      omega
    have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase ro)
    have ne := ne_of_mem_erase ro
    have bad : ¬(r∈shared n ∨ r∈shared m) := fun h => diff (known r ro h)
    exact diff ((local_fact hn pf pr ne div (fun h => bad (Or.inl h))).trans
      (by rw [val]; exact (local_fact hm pm pr ne (val ▸ div) (fun h => bad (Or.inr h))).symm))
  intro r hr
  by_cases two : r=2
  · exact two ▸ binary
  · by_contra bad
    exact empty ⟨r,mem_filter.mpr ⟨mem_erase.mpr ⟨two,hr⟩,bad⟩⟩

theorem unique {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Erdos1052.IsUnitaryPerfect m)
    (binary : n.factorization 2=m.factorization 2) (same : shared n=shared m)
    (vals : ∀ r∈shared n,n.factorization r=m.factorization r) : n=m := by
  have f := forced_all hn hm binary (fun r _ h => vals r (h.elim id (fun a => same ▸ a)))
  have g := forced_all hm hn binary.symm (fun r _ h => (vals r (h.elim (fun a => same ▸ a) id)).symm)
  apply Nat.eq_of_factorization_eq hn.2.ne' hm.2.ne'
  intro p
  by_cases pf : p∈n.primeFactors
  · exact f p pf
  by_cases pm : p∈m.primeFactors
  · exact (g p pm).symm
  rw [←Nat.support_factorization,Finsupp.notMem_support_iff] at pf pm
  rw [pf,pm]

#print axioms incoming
#print axioms unique
end UnitaryResearch.UnitaryClosure
