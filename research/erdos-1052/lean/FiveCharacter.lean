import SharedLayerCount
import SharedParts
/-! Exact residue restrictions on the suppliers of five. -/
namespace UnitaryResearch.FiveCharacter
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.AllNodes
set_option maxHeartbeats 2000000

theorem charge {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (sole : shared n={5}) (mem : q∈withoutThree n) (qr : q%8=3) : 5∣q+1 := by
  have out : 3∉shared n := by simp [sole]
  have res := (residues hn od out mem).2.1
  by_contra absent
  obtain ⟨C,sub,v,vp,eq,edge⟩ := SharedParts.parts hn (mem_of_mem_erase mem)
    (fun r hr => by rw [sole,mem_singleton] at hr; exact hr ▸ absent)
  let u := ∏ c∈C,c
  have three := (mem_sdiff.mp (OddPressure.absent hn od out).1).1
  have dvd3 : 3∣X n 3 := dvd_pow_self 3 (by
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase three); omega)
  have yes c (hc : c∈C) : c∈withoutThree n := mem_erase.mpr
    ⟨fun same => by have bad := dvd3.trans (same ▸ (edge c hc).1); omega,SplitModel.subset (sub hc)⟩
  have odd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro even
    obtain ⟨c,hc,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (even_iff_two_dvd.mp even)
    exact (residues hn od out (yes c hc)).2.2.1.not_two_dvd_nat dv
  have um : (u:ZMod 3)=1 := by
    dsimp [u]; push_cast
    have each c (hc : c∈C) : (c:ZMod 3)=1 := by
      rw [←ZMod.natCast_mod c 3,(residues hn od out (yes c hc)).2.1]; rfl
    rw [prod_congr rfl each,prod_const_one]
  change q+1=2^v*u at eq
  have low : v<3 := by
    by_contra! big
    have dv : 8∣q+1 := eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 big) u
    omega
  have vtwo : v=2 := by
    by_contra ne
    have one : v=1 := by omega
    obtain ⟨k,hk⟩ := odd
    rw [one,pow_one,hk] at eq
    omega
  rw [vtwo] at eq
  have e := congrArg (fun k : ℕ => (k:ZMod 3)) eq
  push_cast at e
  rw [um,←ZMod.natCast_mod q 3,res] at e
  contradiction

theorem base_class {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (sole : shared n={5}) (pf : p∈O n) (p3 : p≠3) (p8 : p%8=3) (oe : Odd (n.factorization p)) :
    p%120=19 ∧ 5∣1+X n p := by
  have out : 3∉shared n := by simp [sole]
  have three := (mem_sdiff.mp (OddPressure.absent hn od out).1).1
  have inP : X n p∈withoutThree n := mem_erase.mpr
    ⟨fun eq => p3 (ComponentModel.inject pf three eq),mem_image.mpr ⟨p,pf,rfl⟩⟩
  obtain ⟨k,ek⟩ := oe
  have pw8 : X n p%8=3 := by
    unfold X
    rw [ek,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (p^2),Nat.pow_mod p, p8]
    norm_num [p8]
  have dv := charge hn od sole inP pw8
  have pm3 : p%3=1 := by
    have hm := (residues hn od out inP).2.1
    change p^n.factorization p%3=1 at hm
    have skip : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase pf))).mp d).symm
    by_contra ne
    have rem : p%3=2 := by omega
    have hit := (UnitaryResearch.three_hit p (n.factorization p) (show n.factorization p≠0 by omega)).mpr ⟨rem,⟨k,ek⟩⟩
    omega
  have pm5 : p%5=4 := by
    have e := (ZMod.natCast_eq_zero_iff (X n p+1) 5).mpr dv
    change (↑(p^n.factorization p+1):ZMod 5)=0 at e
    push_cast at e
    let u : ZMod 5 := (p:ZMod 5)
    have table : ∀ x : ZMod 5,x^2=1 ∨ x^2=-1 ∨ x=0 := by decide +kernel
    have u2 := table u
    have eq : u^(2*k+1)=-1 := by change (p:ZMod 5)^(2*k+1)=-1; rw [ek] at e; linear_combination e
    have claim : u=-1 := by
      rcases u2 with sq|sq|zero
      · simpa [pow_succ,pow_mul,sq] using eq
      · have es := congrArg (fun x : ZMod 5 => x^2) eq
        have pw : (u^(2*k+1))^2=(u^2)^(2*k+1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        rw [pw,sq,Odd.neg_pow (show Odd (2*k+1) from ⟨k,rfl⟩),one_pow] at es
        norm_num at es
        contradiction
      · rw [zero,zero_pow (by omega)] at eq
        contradiction
    have val := congrArg ZMod.val claim
    exact (show p%5=4 from by simpa [u] using val)
  exact ⟨by omega,by simpa [add_comm] using dv⟩

#print axioms charge
#print axioms base_class
end UnitaryResearch.FiveCharacter
