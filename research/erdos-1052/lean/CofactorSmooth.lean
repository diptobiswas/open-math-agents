import PrimitiveShift
import CofactorGrowth
/-! Each repeated odd component forces an odd prime in the cofactor
that is one modulo twice the exact exponent. -/
namespace UnitaryResearch.CofactorSmooth
open Nat Finset UnitaryResearch.CofactorBalance UnitaryResearch.ComponentModel
set_option maxHeartbeats 1800000
theorem witness {n p : ℕ} (hp : p∈O n) (eg : 2≤n.factorization p) :
    ∃ q∈(cof n).primeFactors,orderOf (p:ZMod q)=2*n.factorization p ∧ 2*n.factorization p∣q-1 := by
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have pn:=ne_of_mem_erase hp
  obtain ⟨q,qp,qd,ord,step⟩:=PrimitiveIndex.shift (by have :=pp.two_le;omega : 3≤p) (pp.odd_of_ne_two pn) eg
  have hq:=Nat.le_of_dvd (show 0<q-1 by have :=qp.two_le;omega) step
  have nc : q≠2 := by omega
  have inside:=CofactorOne.supplier hp qp nc (by simpa only [X,Nat.add_comm 1] using qd)
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,inside,(positive n).ne'⟩,ord,step⟩
theorem cap {n p P : ℕ} (hp : p∈O n) (Pg : 3≤P) (small : ∀ q∈(cof n).primeFactors,q≤P) :
    2*n.factorization p≤P-1 := by
  by_cases eg : 2≤n.factorization p
  · obtain ⟨q,hm,_,dv⟩:=witness hp eg
    have qp:=Nat.prime_of_mem_primeFactors hm
    have :=Nat.le_of_dvd (show 0<q-1 by have :=qp.two_le;omega) dv
    have :=small q hm
    omega
  · omega

def budget (P : ℕ) := ∏ p∈(range (P+1)).filter Nat.Prime,p^((P-1)/2)
theorem cofactor_dvd {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P) (small : ∀ q∈(cof n).primeFactors,q≤P) :
    cof n∣budget P := by
  have cd:=CofactorPairModel.cof_dvd hn
  have le:=(Nat.factorization_le_iff_dvd (positive n).ne' hn.2.ne').mpr cd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (positive n).ne']
  apply dvd_trans (b:=∏ q∈(cof n).primeFactors,q^((P-1)/2))
  · apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    apply pow_dvd_pow
    have e:=cap (CofactorPairModel.base hn hq) Pg small
    have :=le q
    omega
  · apply Finset.prod_dvd_prod_of_subset
    intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (by have :=small q hq;omega),Nat.prime_of_mem_primeFactors hq⟩

theorem effective {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Pg : 3≤P) (small : ∀ q∈(cof n).primeFactors,q≤P) :
    let B:=budget P
    let K:=Nat.log 3 B+1
    n≤(6*K*B)^(2^K) := by
  have bp : 0<budget P := Finset.prod_pos (fun q hq => pow_pos (mem_filter.mp hq).2.pos _)
  have low:=Nat.le_of_dvd bp (cofactor_dvd hn Pg small)
  have l:=Nat.log_mono_right (b:=3) low
  have prev:=CofactorGrowth.effective hn
  apply prev.trans
  gcongr
  · exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) bp)
  · decide
#print axioms witness
#print axioms effective
end UnitaryResearch.CofactorSmooth
