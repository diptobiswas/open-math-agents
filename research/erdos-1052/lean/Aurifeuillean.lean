import BinaryLayers

/-! Coprime residue obstructions in the Aurifeuillean factors of 4^d+1. -/
namespace UnitaryResearch.Aurifeuillean
open Nat

private theorem no_twentyfive {d : ℕ} (five : ¬5∣d) : ¬25∣4^d+1 := by
  have eq : d=10*(d/10)+d%10 := by omega
  have m : Nat.ModEq 25 (4^10) 1 := by decide
  have rem := (m.pow (d/10)).mul (Nat.ModEq.refl (4^(d%10)))
  rw [←pow_mul,←pow_add,←eq,one_pow,one_mul] at rem
  change 4^d%25=4^(d%10)%25 at rem
  have r : d%10<10 := Nat.mod_lt _ (by decide)
  generalize he : d%10 = z at rem r
  interval_cases z <;> norm_num at rem <;> omega

private def U (x : ℕ) := 2*x*(x-1)+1
private def V (x : ℕ) := 2*x*(x+1)+1

private theorem factors {d : ℕ} (res : d%8=5 ∨ d%8=7) :
    ∃ s : ℕ, U (2^s)*V (2^s)=4^d+1 ∧ U (2^s)+2^(s+2)=V (2^s) ∧
      ((U (2^s)%15=10 ∧ V (2^s)%15=11) ∨ (U (2^s)%15=8 ∧ V (2^s)%15=10)) := by
  let s := d/2
  let x := 2^s
  have xp : 1≤x := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide : (2:ℕ)≠0))
  have sub : x-1+1=x := by omega
  have form : d=2*s+1 := by dsimp [s]; omega
  have p4 : 4^d+1=4*x^4+1 := by
    have val : 4^d=4*x^4 := calc
      4^d = ((2:ℕ)^2)^d := rfl
      _ = 2^(2+s*4) := by rw [←pow_mul]; congr 1; omega
      _ = 4*x^4 := by rw [pow_add,pow_mul]; rfl
    rw [val]
  refine ⟨s,?_,?_,?_⟩
  · change U x*V x=_
    rw [p4]
    dsimp [U,V]
    nlinarith only [congrArg (fun z : ℕ => z*x^3) sub,congrArg (fun z : ℕ => z*x^2) sub,congrArg (fun z : ℕ => z*x) sub]
  · change U x+2^(s+2)=V x
    rw [pow_add]
    change U x+x*4=V x
    dsimp [U,V]
    nlinarith only [congrArg (fun z : ℕ => z*x) sub]
  · have mod_x (r : ℕ) (hr : s=4*(s/4)+r) :
        Nat.ModEq 15 x (2^r) := by
      have m : Nat.ModEq 15 (2^4) 1 := by decide
      have e := (m.pow (s/4)).mul (Nat.ModEq.refl (2^r))
      rwa [←pow_mul,←pow_add,←hr,one_pow,one_mul] at e
    have uv (c : ℕ) (hc : c=4 ∨ c=8) (hm : Nat.ModEq 15 x c) :
        Nat.ModEq 15 (U x) (U c) ∧ Nat.ModEq 15 (V x) (V c) := by
      have subm : Nat.ModEq 15 (x-1) (c-1) := by
        change (x-1)%15=(c-1)%15
        change x%15=c%15 at hm
        rcases hc with rfl|rfl <;> omega
      exact ⟨(((Nat.ModEq.refl 2).mul hm).mul subm).add_right 1,
        (((Nat.ModEq.refl 2).mul hm).mul (hm.add_right 1)).add_right 1⟩
    rcases res with r|r
    · have ⟨u,v⟩ := uv 4 (Or.inl rfl) (mod_x 2 (by dsimp [s]; omega))
      exact Or.inl ⟨u,v⟩
    · have ⟨u,v⟩ := uv 8 (Or.inr rfl) (mod_x 3 (by dsimp [s]; omega))
      exact Or.inr ⟨u,v⟩

theorem two_primes {d : ℕ} (res : d%8=5 ∨ d%8=7) (five : ¬5∣d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p≠2 ∧ q≠2 ∧ p≠5 ∧ q≠5 ∧
      p%3=2 ∧ q%3=2 ∧ p∣4^d+1 ∧ q∣4^d+1 := by
  obtain ⟨s,eq,diff,re⟩ := factors res
  let u := U (2^s)
  let v := V (2^s)
  change u*v=4^d+1 at eq
  change u+2^(s+2)=v at diff
  have ou : ¬2∣u := by dsimp [u,U]; rw [Nat.mul_assoc]; omega
  have ov : ¬2∣v := by dsimp [v,V]; rw [Nat.mul_assoc]; omega
  have apart {p : ℕ} (hp : p.Prime) (du : p∣u) (dv : p∣v) : False := by
    rw [←diff] at dv
    have power := (Nat.dvd_add_right du).mp dv
    have two := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow power)
    exact ou (two ▸ du)
  have split (j k : ℕ) (jj : j%15=10) (kk : k%3=2) (k5 : ¬5∣k) (eq' : j*k=4^d+1)
      (ej : ¬2∣j) (ek : ¬2∣k) (cop : ∀ p : ℕ,p.Prime → p∣j → p∣k → False) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p≠2 ∧ q≠2 ∧ p≠5 ∧ q≠5 ∧
        p%3=2 ∧ q%3=2 ∧ p∣4^d+1 ∧ q∣4^d+1 := by
    obtain ⟨l,el⟩ : 5∣j := by omega
    have l5 : ¬5∣l := by
      intro hit
      obtain ⟨z,ez⟩ := hit
      exact no_twentyfive five ⟨z*k,by rw [←eq',el,ez]; ring⟩
    obtain ⟨p,pp,pl,pm⟩ := BinaryLayers.factor_two_mod_three (show l%3=2 by omega)
    obtain ⟨q,qp,qk,qm⟩ := BinaryLayers.factor_two_mod_three kk
    have pj := pl.trans (show l∣j by rw [el]; exact dvd_mul_left _ _)
    exact ⟨p,q,pp,qp,(fun same => cop p pp pj (same ▸ qk)),
      (fun e => ej (e ▸ pj)),(fun e => ek (e ▸ qk)),(fun e => l5 (e ▸ pl)),(fun e => k5 (e ▸ qk)),
      pm,qm,eq' ▸ dvd_mul_of_dvd_left pj k,eq' ▸ dvd_mul_of_dvd_right qk j⟩
  change (u%15=10 ∧ v%15=11) ∨ (u%15=8 ∧ v%15=10) at re
  rcases re with ⟨eu,ev⟩|⟨eu,ev⟩
  · exact split u v eu (by omega) (by omega) eq ou ov (fun _ pp du dv => apart pp du dv)
  · exact split v u ev (by omega) (by omega) ((Nat.mul_comm _ _).trans eq) ov ou (fun _ pp dv du => apart pp du dv)

#print axioms two_primes
end UnitaryResearch.Aurifeuillean
