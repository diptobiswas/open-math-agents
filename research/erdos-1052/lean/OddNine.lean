import SmoothRectangle
import ThreeAnchor
/-! With an odd binary exponent and at least two threes, a unique shared prime must be three. -/
namespace UnitaryResearch.OddNine
open Finset UnitaryResearch.ComponentModel UnitaryResearch.SplitModel UnitaryResearch.AllNodes UnitaryResearch.ResidueSmooth
set_option maxHeartbeats 2500000

theorem exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2)) (out : 3∉shared n) :
    n.factorization 3 = (1+2^n.factorization 2).factorization 3 := by
  have dvd := od.nat_add_dvd_pow_add_pow 2 1
  exact UnitaryClosure.local_fact hn (two hn) Nat.prime_three (by decide) (by simpa only [X,one_pow,add_comm] using dvd) out

theorem count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : (O n).card ≤ 1+n.factorization 2 := by
  apply ThreeAnchor.budget hn (O n) (erase_subset _ _)
  rw [←prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have odd := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two (ne_of_mem_erase hp)
  obtain ⟨j,hj⟩ := odd.pow (n:=n.factorization p)
  change 2∣1+p^n.factorization p
  omega

theorem high {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2)) (out : 3∉shared n)
    (nine : 2≤n.factorization 3) : 9≤n.factorization 2 := by
  by_contra! low
  have val := exponent hn od out
  have opts : n.factorization 2=1 ∨ n.factorization 2=3 ∨ n.factorization 2=5 ∨ n.factorization 2=7 := by
    obtain ⟨j,hj⟩ := od
    omega
  obtain ⟨c,_⟩ := OddPressure.absent hn od out
  have m := (mem_sdiff.mp c).1
  have bad3 (ea : n.factorization 2=3) : False := by
    have e3 : n.factorization 3=2 := by rw [val,ea]; decide +kernel
    have cc := count hn
    have size : (withoutThree n).card≤3 := by
      have s : X n 3∈P n := mem_image.mpr ⟨3,m,rfl⟩
      rw [withoutThree,card_erase_of_mem s]
      have u : (P n).card=(O n).card := card_image_of_injOn inject
      omega
    have ab : SparseState.abund (withoutThree n)≤(8/7:ℚ)^3 := by
      unfold SparseState.abund
      calc _ ≤ ∏ _q∈withoutThree n,(8/7:ℚ) := prod_le_prod (fun p _ => by positivity) (fun q hq => by
                have hi : (7:ℚ)≤q := by exact_mod_cast (residues hn od out hq).1
                linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<7) hi])
           _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) size
    have eq := balance hn m
    rw [ea,e3] at eq
    norm_num at eq ab
    linarith
  rcases opts with h|h|h|h
  · rw [h,show (1+2^1:ℕ).factorization 3=1 by decide +kernel] at val; omega
  · exact bad3 h
  · rw [h,show (1+2^5:ℕ).factorization 3=1 by decide +kernel] at val; omega
  · rw [h,show (1+2^7:ℕ).factorization 3=1 by decide +kernel] at val; omega

theorem five_needed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (out : 3∉shared n) (e3 : n.factorization 3=2) : 5∈shared n := by
  by_contra five
  obtain ⟨c,miss⟩ := OddPressure.absent hn od out
  have m := mem_of_mem_erase (mem_sdiff.mp c).1
  have d : 5∣1+X n 3 := by rw [X,e3]; decide
  have pf := (show Nat.Prime 5 by decide).dvd_mul.mp (d.trans (SieveConstraints.shifted_component_dvd hn m)) |>.resolve_left (by decide)
  have e := UnitaryClosure.local_fact hn m (show Nat.Prime 5 by decide) (by decide) d five
  have e5 : n.factorization 5=1 := by rw [e,X,e3]; decide +kernel
  have f : X n 5∈P n := mem_image.mpr ⟨5,mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,pf,hn.2.ne'⟩⟩,rfl⟩
  exact miss _ f (by rw [X,e5]; decide)

theorem no_lone_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (out : 3∉shared n) (nine : 2≤n.factorization 3) (only : shared n⊆{5}) : False := by
  have a := high hn od out nine
  obtain ⟨L,sub,term,path⟩ := oddForest hn od out
  have cap := SmoothRectangle.five (L:=L) (fun q hq => by
    obtain ⟨low,res,odd,pp⟩ := residues hn od out (sub hq)
    obtain ⟨j,hj⟩ := odd
    have ev : 2∣q+1 := by omega
    refine ⟨low,res,pp,(q+1).factorization 2,(q+1).factorization 5,
      Nat.prime_two.factorization_pos_of_dvd (by omega) ev,PrimeForest.smooth_pair (by decide) ?_⟩
    intro r pr ne dv
    exact mem_singleton.mp (only (term q hq r pr ne dv)))
  have eq := balance hn (mem_sdiff.mp (OddPressure.absent hn od out).1).1
  have b := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) a
  have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) nine
  norm_num at b e
  have bp : 1+1/(2:ℚ)^n.factorization 2 ≤ 513/512 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<512) b]
  have ep : 1+1/(3:ℚ)^n.factorization 3 ≤ 10/9 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<9) e]
  have cp := path.trans cap
  have tot := mul_le_mul (mul_le_mul bp ep (by positivity) (by positivity)) cp
    (show 0≤SparseState.abund (withoutThree n) by unfold SparseState.abund; positivity) (by positivity)
  rw [eq] at tot
  norm_num at tot

theorem two_shared {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (od : Odd (n.factorization 2))
    (nine : 2≤n.factorization 3) (out : 3∉shared n) : 2≤(shared n).card := by
  by_contra! few
  by_cases f : 5∈shared n
  · apply no_lone_five hn od out nine
    exact fun p hp => mem_singleton.mpr (card_le_one.mp (by omega : (shared n).card≤1) p hp 5 f)
  have e : 3≤n.factorization 3 := by
    by_contra! lt
    exact f (five_needed hn od out (by omega))
  have small : mass (shared n)≤1/7 := by
    calc _ ≤ ∑ _p∈shared n,(1/7:ℚ) := sum_le_sum (fun p hp => by
            have pr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
            have n2 := ne_of_mem_erase (mem_filter.mp hp).1
            have n3 : p≠3 := fun h => out (h ▸ hp)
            have n5 : p≠5 := fun h => f (h ▸ hp)
            have lo : 7≤p := by by_contra! h; interval_cases p <;> first | contradiction | norm_num at pr
            exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lo))
         _ ≤ _ := by
           rw [sum_const,nsmul_eq_mul]
           have q : ((shared n).card:ℚ)≤1 := by exact_mod_cast (show (shared n).card≤1 by omega)
           linarith
  have total := OddPressure.transfer (K:=7) (B:=9) (E:=3) hn od (by decide) (high hn od out nine) e small (by norm_num)
  norm_num at total

#print axioms two_shared
end UnitaryResearch.OddNine
