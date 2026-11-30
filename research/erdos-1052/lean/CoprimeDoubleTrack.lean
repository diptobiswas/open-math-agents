import CofactorChainLossPressure
import Mathlib.FieldTheory.Finite.Basic
/-! A complete run of x -> 2x-1 from an odd x cannot reach step φ(x).
Bounds on the head therefore bound every possible whole run, even when
other tracks interleave. -/
namespace UnitaryResearch.CoprimeDoubleTrack
open Nat Finset
open UnitaryResearch.CoprimeChainLoss (loss remain probability exact_num)
open UnitaryResearch.CoprimeChainCover (raised)
set_option maxHeartbeats 1100000
def atStep (s j : ℕ) :=2^j*(s-1)+1
def block (s len : ℕ) := (List.range len).map (atStep s)
def Edge (x y : ℕ) := y+1=2*x
theorem first {s : ℕ} (sp : 0<s) : atStep s 0=s :=by simp [atStep];omega
theorem next (s j : ℕ) : Edge (atStep s j) (atStep s (j+1)) :=by unfold Edge atStep;rw [pow_succ];ring
theorem start {s : ℕ} (sp : 0<s) (j : ℕ) : s ≤ atStep s j :=by
  have h:=Nat.mul_le_mul_right (s-1) (Nat.one_le_pow j 2 (by decide));simp only [one_mul] at h;dsimp [atStep];omega
theorem serial (s len : ℕ) : (block s len).IsChain Edge :=by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simpa [block] using next s i
theorem collision {s : ℕ} (odd : Odd s) (sp : 2 ≤ s) : s∣atStep s s.totient :=by
  have co : Nat.Coprime 2 s :=Nat.coprime_two_left.mpr odd
  have mod:=Nat.ModEq.pow_totient co
  have m:=(mod.mul_right (s-1)).add_right 1
  have v : 1*(s-1)+1=s :=by omega
  rw [v] at m
  apply Nat.dvd_of_mod_eq_zero
  change _ % s = s % s at m
  simpa only [atStep,Nat.mod_self] using m
theorem length_bound {s len : ℕ} (sp : 2 ≤ s) (odd : Odd s)
    (clean : (block s len).Pairwise Nat.Coprime) : len ≤ s.totient :=by
  by_contra! bad
  have tp:=Nat.totient_pos.mpr (by omega : 0<s)
  have cp:=List.pairwise_iff_getElem.mp clean 0 s.totient (by simp [block];omega) (by simpa [block] using bad) tp
  simp only [block,List.getElem_map,List.getElem_range,first (by omega : 0<s)] at cp
  exact (by have h:=cp.gcd_eq_one;rw [Nat.gcd_eq_left (collision odd sp)] at h;omega : False)
theorem compose (s i j : ℕ) : atStep (atStep s i) j=atStep s (i+j) :=by
  simp only [atStep,Nat.add_sub_cancel,pow_add];ring
theorem general_length {s len : ℕ} (sp : 2 ≤ s) (clean : (block s len).Pairwise Nat.Coprime) :
    len ≤ 2*s :=by
  by_contra! long
  let t:=atStep s 1
  have tv : t=2*(s-1)+1 :=by simp [t,atStep]
  have tp : 2≤t :=by omega
  have odd : Odd t :=⟨s-1,tv⟩
  have fi:=collision odd tp
  have div : t∣atStep s (1+t.totient) := by rw [←compose];exact fi
  have bound:=Nat.totient_le t
  have pos:=Nat.totient_pos.mpr (by omega : 0<t)
  have cp:=List.pairwise_iff_getElem.mp clean 1 (1+t.totient) (by simp [block];omega)
    (by simp [block];omega) (by omega)
  simp only [block,List.getElem_map,List.getElem_range] at cp
  change t.Coprime (atStep s (1+t.totient)) at cp
  have h:=cp.gcd_eq_one
  rw [Nat.gcd_eq_left div] at h;omega
theorem loss_bound {s len : ℕ} (sp : 2 ≤ s) : loss (block s len) ≤ 2/((s:ℚ)-1) :=by
  have b:=CoprimeChainLoss.pieces (R:=Edge) (fun x y (e : y+1=2*x) => by omega) sp [block s len]
    (by intro J h;simp only [List.mem_singleton] at h;exact h ▸ serial s len)
    (by intro y hy;simp only [List.flatten_cons,List.flatten_nil,List.append_nil, block,List.mem_map] at hy
        obtain ⟨i,_,rfl⟩:=hy;exact start (by omega) i)
  simpa using b
#print axioms general_length
#print axioms length_bound
#print axioms loss_bound
end UnitaryResearch.CoprimeDoubleTrack
