import MersenneCore
import IntegralGap
/-! An effective upper bound in terms of the odd cofactor left after
dividing the odd part by the binary numerator. -/
namespace UnitaryResearch.CofactorGrowth
open Finset Nat UnitaryResearch.CofactorBalance UnitaryResearch.ComponentModel
set_option maxHeartbeats 1900000

theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let k:=cof n
    let s:=(mixed n).card
    n ≤ (6*(s+1)*k)^(2^(s+1)) := by
  let P:=CofactorBalance.pure n
  let M:=mixed n
  let C:=insert 2 M
  let base:=∏ p∈P,X n p
  let numer:=∏ p∈P,(1+X n p)
  let raw:=C.toList.map (X n)
  let L:=raw.mergeSort (·≤·)
  have perm : List.Perm L raw := List.mergeSort_perm raw _
  have two_out : 2∉M := fun z => notMem_erase 2 n.primeFactors (mem_filter.mp z).1
  have inc : M⊆O n := filter_subset _ _
  have bigprod (f : ℕ→ℕ) : (∏ p∈P,f p)*(∏ p∈C,f p)=∏ p∈n.primeFactors,f p := by
    have split:=prod_sdiff (f:=f) inc
    change (∏ p∈P,f p)*(∏ p∈M,f p)=∏ p∈O n,f p at split
    rw [←mul_prod_erase _ f (two hn)]
    change _=f 2*(∏ p∈O n,f p)
    dsimp only [C]
    rw [prod_insert two_out,←split];ring
  have len : L.length=M.card+1 := by
    rw [perm.length_eq,List.length_map,length_toList,show C=insert 2 M from rfl,card_insert_of_notMem two_out]
  have den : base*L.prod=n := by
    rw [perm.prod_eq,prod_map_toList]
    exact (bigprod (X n)).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have eq : numer*IntegralGap.raised L=2*base*L.prod := by
    rw [Nat.mul_assoc,den]
    unfold IntegralGap.raised
    rw [(perm.map _).prod_eq,List.map_map,prod_map_toList]
    change (∏ p∈P,(1+X n p))*(∏ p∈C,(X n p+1))=2*n
    simp_rw [Nat.add_comm (X n _) 1]
    exact (bigprod _).trans (UnitaryResearch.unitary_product hn)
  have positive p (hp : p∈n.primeFactors) : 0<X n p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have bp : 0<base := prod_pos (fun p hp => positive p (mem_of_mem_erase (mem_sdiff.mp hp).1))
  have lpos (q : ℕ) (hq : q∈L) : 0<q := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hq)
    have m : p∈C := mem_toList.mp hp
    rcases mem_insert.mp m with rfl|h
    · exact positive _ (two hn)
    · exact positive _ (mem_of_mem_erase (inc h))
  have cert:=IntegralGap.iter L (List.sortedLE_mergeSort.pairwise) lpos bp (Nat.succ_pos M.card) len.le eq
  rw [den,len] at cert
  have le : 2*(M.card+1)*base≤6*(M.card+1)*cof n := by
    have b:=MersenneCore.mass hn
    change base≤3*cof n at b
    nlinarith only [Nat.mul_le_mul_left (2*(M.card+1)) b]
  exact (Nat.le_mul_of_pos_left n (by positivity : 0<2*(M.card+1))).trans (cert.trans (Nat.pow_le_pow_left le _))

theorem effective {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let k:=cof n
    let K:=Nat.log 3 k+1
    n≤(6*K*k)^(2^K) := by
  have card : (mixed n).card≤Nat.log 3 (cof n) := (Nat.le_log_iff_pow_le (by decide : 1<3) (positive n).ne').mpr (size n)
  have initial:=bound hn
  apply initial.trans
  have pos := positive n
  gcongr
  · exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) pos)
  · decide
#print axioms effective
end UnitaryResearch.CofactorGrowth
