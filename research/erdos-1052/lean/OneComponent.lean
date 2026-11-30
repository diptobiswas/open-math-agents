import AbundancyExchange

/-! An elementary test for constructions that raise one exponent and adjoin
one fresh prime power, preserving all other components. -/
namespace UnitaryResearch.OneComponent
open UnitaryResearch.AbundancyExchange

structure Move (n v : ℕ) where
  p : ℕ
  q : ℕ
  e : ℕ
  s : ℕ
  f : ℕ
  rest : ℕ
  pp : p.Prime
  qp : q.Prime
  ep : 0<e
  sp : 0<s
  fp : 0<f
  rp : 0<rest
  pc : p.Coprime rest
  fresh : ¬q∣n
  old : n=p^e*rest
  new : v=p^(e+s)*q^f*rest

theorem prime_sum {p a : ℕ} (hp : p.Prime) (ha : 0<a) : unitarySum (p^a)=1+p^a := by
  simp only [unitarySum,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton,Nat.factorization_pow_self hp]

theorem equation {n v : ℕ} (h : Move n v) (hn : Erdos1052.IsUnitaryPerfect n)
    (hv : Erdos1052.IsUnitaryPerfect v) : (h.p^h.s-1)*h.q^h.f=h.p^(h.e+h.s)+1 := by
  obtain ⟨p,q,e,s,f,m,pp,qp,ep,sp,fp,mp,pc,fresh,rfl,rfl⟩ := h
  dsimp
  have qc := qp.coprime_iff_not_dvd.mpr fresh
  have qp' : q.Coprime p := qc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p ep.ne') _)
  have qm : q.Coprime m := qc.coprime_dvd_right (dvd_mul_left _ _)
  have old := (perfect_iff hn.2).mp hn
  have new := (perfect_iff hv.2).mp hv
  rw [unitarySum_mul (pow_ne_zero _ pp.ne_zero) mp.ne' (pc.pow_left _),prime_sum pp ep] at old
  rw [unitarySum_mul (mul_ne_zero (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ qp.ne_zero)) mp.ne'
        ((pc.pow_left _).mul_left (qm.pow_left _)),
      unitarySum_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ qp.ne_zero)
        ((qp'.symm.pow_left _).pow_right _),
      prime_sum pp (by omega),prime_sum qp fp] at new
  have positive : 0<unitarySum m  := by
    unfold unitarySum
    apply Finset.prod_pos
    intro p _; positivity
  have eq : ((1+p^(e+s))*(1+q^f))*unitarySum m = ((1+p^e)*(p^s*q^f))*unitarySum m := by
    rw [new,show (1+p^e)*(p^s*q^f)*unitarySum m=(1+p^e)*unitarySum m*(p^s*q^f) by ring,old,pow_add]
    ring
  have reduced := Nat.eq_of_mul_eq_mul_right positive eq
  have z : 1≤p^s := Nat.one_le_pow _ _ pp.pos
  rw [pow_add] at reduced ⊢
  rw [Nat.sub_mul,one_mul,Nat.sub_eq_iff_eq_add (by simpa using Nat.mul_le_mul_right (q^f) z)]
  nlinarith

private theorem base_congr (x : ℕ) (hx : 0<x) : Nat.ModEq (x-1) x 1 :=
  ((Nat.modEq_iff_dvd' (show 1≤x by omega)).mpr (dvd_refl _)).symm

theorem shape {p s e y : ℕ} (pp : p.Prime) (sp : 0<s)
    (eq : (p^s-1)*y=p^(e+s)+1) : (p=2 ∧ (s=1 ∨ s=2)) ∨ (p=3 ∧ s=1) := by
  have pv := pp.two_le
  have ppos := pp.pos
  have xpos : 0<p^s := pow_pos ppos _
  have dvd : p^s-1 ∣ p^(e+s)+1 := ⟨y,eq.symm⟩
  have red : Nat.ModEq (p^s-1) (p^(e+s)) (p^((e+s)%s)) := by
    let N := e+s
    have h := (base_congr (p^s) xpos).pow (N/s)
    rw [one_pow,←pow_mul] at h
    have H := (Nat.ModEq.refl (p^(N%s))).mul h
    rw [←pow_add,Nat.mod_add_div,mul_one] at H
    exact H
  have small := Nat.modEq_zero_iff_dvd.mp ((red.add_right 1).symm.trans dvd.modEq_zero_nat)
  have le := Nat.le_of_dvd (by positivity) small
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
  have rle : (e+(t+1))%(t+1) ≤ t := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have powle := Nat.pow_le_pow_right ppos rle
  rw [pow_succ] at le
  have Apos : 1≤p^t := Nat.one_le_pow _ _ ppos
  change p^t*p-1 ≤ p^((e+(t+1))%(t+1))+1 at le
  have ineq : p^t*p ≤ p^t+2 := by omega
  by_cases zero : t=0
  · subst t
    simp at ineq
    omega
  · have leP : p≤p^t := Nat.le_pow (by omega)
    have psmall : p=2 := by nlinarith
    subst p
    have two : t≤1 := by
      by_contra! high
      have b := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t by omega)
      omega
    exact Or.inl ⟨rfl,by omega⟩

#print axioms equation
#print axioms shape
end UnitaryResearch.OneComponent
