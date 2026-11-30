import CoprimeDoubleTrack
import PrimitiveShift
/-! A cycle of shifted semiprimes can repeat only a Mersenne base to
exponent two. The resulting full doubled run is composite somewhere for
every Mersenne exponent h >= 3. -/
namespace UnitaryResearch.SemiprimeRunObstruction
open Nat Finset UnitaryResearch.CoprimeDoubleTrack
set_option maxHeartbeats 2000000
theorem small_exponent {p e g k : ℕ} (pg : 3≤p) (odd : Odd p)
    (eq : (p-1)*g=p^e-1) (pow : g∣2^k) : e≤2 :=by
  by_contra! ge
  obtain ⟨q,pr,div,ord⟩:=PrimitiveIndex.primitive pg odd ge
  have h:=PrimitiveIndex.eval_dvd (b:=p) (by omega : 2≤p) (one_dvd e) (by omega : 1<e)
  simp only [pow_one,←eq] at h
  have can:=(Nat.mul_dvd_mul_iff_left (by omega : 0<p-1)).mp h
  have q2:=(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow (div.trans (can.trans pow)))
  obtain ⟨o,d⟩:=PrimitiveIndex.order (by omega : 2≤p) (by omega : 0<e) pr div
  rw [←o,ord,q2] at d
  have :=Nat.le_of_dvd (by decide : 0<2-1) d
  omega
def value (h j : ℕ) := 1+2^j*(2^h-2)
private theorem fifth {u : ℕ} (up : 2≤u) : ¬ (u^10-u^5+1).Prime :=by
  let d:=u^2-u+1
  have a : u≤u^2 :=by simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<u) (by decide : 1≤2))
  have b : u^5≤u^10 :=Nat.pow_le_pow_right (by omega) (by decide)
  have less : u^2<u^5 :=Nat.pow_lt_pow_right (by omega) (by decide)
  have c : u^5+u^5≤u^10 :=by
    have m:=Nat.mul_le_mul_left (u^5) (show 2≤u^5 from up.trans (Nat.le_self_pow (by decide) _))
    rw [show u^10=u^5*u^5 by ring];omega
  have dv : d∣u^10-u^5+1 :=by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(u:ℤ)^8+u^7-u^5-u^4-u^3+u+1,?_⟩
    dsimp [d];push_cast [Nat.cast_sub a,Nat.cast_sub b];ring
  have di : 1<d :=by dsimp [d];have :=Nat.pow_lt_pow_right (by omega : 1<u) (by decide : 1<2);simp only [pow_one] at this;omega
  have dl : d<u^10-u^5+1 :=by dsimp [d];omega
  intro pr;rcases pr.eq_one_or_self_of_dvd d dv with z|z <;> omega
private theorem mod_reduce (t : ℕ) : (2:ZMod 11)^t=2^(t%10) :=by
  conv_lhs => rw [←Nat.mod_add_div t 10,pow_add,pow_mul]
  rw [show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
private theorem mod_gate (t : ℕ) (zero : (2:ZMod 11)^t=1) : 5∣t :=by
  have table : ∀j : Fin 10,(2:ZMod 11)^j.val=1 → j.val=0 :=by decide +kernel
  rw [mod_reduce] at zero
  have h:=table ⟨t%10,Nat.mod_lt _ (by decide)⟩ zero
  exact (by decide : 5∣10).trans (Nat.dvd_of_mod_eq_zero h)
theorem top_window {h : ℕ} (big : 3≤h) (all : ∀j<h,h≤j+10 → (value h j).Prime) : False :=by
  by_cases low : h<10
  · have table : ∀ i : Fin 10, (3 : ℕ) ≤ i.val → ∃ j : Fin 10, j.val < i.val ∧ ¬ (value i.val j.val).Prime :=by decide +kernel
    obtain ⟨j,jl,bad⟩:=table ⟨h,low⟩ big
    exact bad (all j jl (by omega))
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    have two : 2≤2^(t+1) :=Nat.le_self_pow (by omega) _
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    let w:ZMod 11:=(2:ZMod 11)^(t+1)-2
    have forced : w=0 :=by
      by_contra! non
      have tab : ∀v : ZMod 11,v≠0 → ∃j : Fin 10,1+(2:ZMod 11)^j.val*v=0 :=by decide +kernel
      let offset:=t+1-10
      have nz : (2:ZMod 11)^offset*w≠0 :=mul_ne_zero (pow_ne_zero _ (by decide)) non
      obtain ⟨j,z⟩:=tab _ nz
      let index:=j.val+offset
      have div : 11∣value (t+1) index :=by
        apply (ZMod.natCast_eq_zero_iff ..).mp
        unfold value;push_cast [Nat.cast_sub two]
        change 1+(2:ZMod 11)^(j.val+offset)*w=0
        simpa only [pow_add,mul_assoc] using z
      have pr:=all index (by dsimp [index,offset];have :=j.isLt;omega) (by dsimp [index,offset];omega)
      have eq:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp div
      have ge:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤t+1)
      norm_num only [Nat.reducePow] at ge
      have m:=Nat.mul_le_mul_right (2^(t+1)-2) (Nat.one_le_pow index 2 (by decide))
      change 11=1+2^index*(2^(t+1)-2) at eq
      omega
    have ten : (2:ZMod 11)^t=1 :=by
      change (2:ZMod 11)^(t+1)-2=0 at forced
      apply mul_right_cancel₀ (show (2:ZMod 11)≠0 by decide)
      rw [one_mul];exact sub_eq_zero.mp (by rwa [←pow_succ])
    obtain ⟨b,tb⟩:=mod_gate t ten
    let u:=2^b
    have bp : 0<b :=by omega
    have ug : 2≤u :=Nat.le_self_pow bp.ne' _
    have tg : 1≤t :=by omega
    have pow : 2^(t-1)*2=2^t :=by rw [←pow_succ,show t-1+1=t by omega]
    have uv : u^5=2^t :=by dsimp [u];rw [←pow_mul,tb];congr 1;omega
    have le := Nat.pow_le_pow_right (by omega : 0<u) (by decide : 5≤10)
    have v : value (t+1) (t-1)=u^10-u^5+1 :=by
      unfold value
      have z : 2^(t+1)-2+2=2^(t+1) :=Nat.sub_add_cancel two
      have h10 : u^10=(2^t)^2 :=by rw [←uv];ring
      have z2:=Nat.sub_add_cancel le
      rw [h10,uv] at z2 ⊢
      rw [pow_succ] at z ⊢
      nlinarith only [z2,congrArg (fun x : ℕ => 2^(t-1)*x) z,pow,congrArg (fun x : ℕ => x*2^t) pow]
    exact fifth ug (v ▸ all (t-1) (by omega) (by omega))

theorem obstruction {h : ℕ} (big : 3≤h) (all : ∀j<h,(value h j).Prime) : False :=
  top_window big (fun j h _ => all j h)

#print axioms top_window
#print axioms small_exponent
#print axioms obstruction
end UnitaryResearch.SemiprimeRunObstruction
