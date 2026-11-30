import OMAStatements.S_oeis_a053403

namespace FibonacciPairResidues
open OMA.S_oeis_a053403

/-- A residue pair is attained by a single genuine positive-integer construction. -/
def Reach (m : ℕ) (a b : ZMod m) : Prop :=
  ∃ x y : ℕ, InP (x,y) ∧ (x : ZMod m) = a ∧ (y : ZMod m) = b

variable {m : ℕ}

private theorem start : Reach m 1 1 := ⟨1,1,InP.base,by simp,by simp⟩

private theorem forward {a b : ZMod m} (h : Reach m a b) : Reach m b (a+b) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  exact ⟨y,x+y,InP.step h,rfl,by simp⟩

private theorem product {a b c d : ZMod m} (h : Reach m a b) (g : Reach m c d) :
    Reach m (a*c) (b*d) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  obtain ⟨u,v,g,rfl,rfl⟩ := g
  exact ⟨x*u,y*v,InP.mul h g,by simp,by simp⟩

/-- The Fibonacci step is injective on the finite set of attained pairs,
hence its inverse also preserves attainability. -/
private theorem backward [NeZero m] {a b : ZMod m} (h : Reach m a b) :
    Reach m (b-a) a := by
  let S := {p : ZMod m × ZMod m // Reach m p.1 p.2}
  let f (p : S) : S := ⟨(p.val.2,p.val.1+p.val.2),forward p.property⟩
  have inj : Function.Injective f := by
    intro u v eq
    have b := congrArg (fun p : S => p.val.1) eq
    have c := congrArg (fun p : S => p.val.2) eq
    change u.val.2 = v.val.2 at b
    change u.val.1+u.val.2=v.val.1+v.val.2 at c
    apply Subtype.ext; exact Prod.ext (add_right_cancel (b ▸ c)) b
  obtain ⟨⟨⟨u,v⟩,g⟩,eq⟩ := Finite.surjective_of_injective inj (⟨(a,b),h⟩ : S)
  have eq' : (v,u+v)=(a,b) := congrArg Subtype.val eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
  simpa using g

private theorem translate [NeZero m] {a b : ZMod m} (h : Reach m a b) :
    Reach m a (b+2*a) := by
  have h0 : Reach m 0 1 := by simpa using backward (start (m:=m))
  have h1 : Reach m 1 0 := by simpa using backward h0
  have sign : Reach m (-1) 1 := by simpa using backward h1
  have z := forward (forward (product (forward h) sign))
  convert z using 1 <;> ring

private theorem line [NeZero m] (k : ℕ) : Reach m 1 (k : ZMod m) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have h : Reach m 0 1 := by simpa using backward (start (m:=m))
    simpa using backward h
  | one => simpa using (start (m:=m))
  | more k h _ =>
    convert translate h using 1
    push_cast
    ring

/-- The generated pairs surject onto the full square modulo every positive
modulus, including non-prime and even moduli. -/
theorem all_residue_pairs (m : ℕ) [NeZero m] (r s : ZMod m) : Reach m r s := by
  have row (b : ZMod m) : Reach m 1 b := by simpa using line (m:=m) b.val
  have col : Reach m r 1 := by simpa using backward (row (r+1))
  simpa using product col (row s)

/-- Every first coordinate already occurs as a second coordinate. -/
theorem first_as_second {p : ℕ × ℕ} (h : InP p) : ∃ x, InP (x,p.1) := by
  induction h with
  | base => exact ⟨1,InP.base⟩
  | step h _ => exact ⟨_,h⟩
  | mul h g ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨u*v,InP.mul hu hv⟩

theorem coordinates_ordered {p : ℕ × ℕ} (h : InP p) : 0 < p.1 ∧ p.1 ≤ p.2 := by
  induction h with
  | base => decide
  | step h ih =>
    simp only at ih ⊢
    omega
  | mul h g ih jh =>
    exact ⟨Nat.mul_pos ih.1 jh.1,Nat.mul_le_mul ih.2 jh.2⟩

/-- The two coordinates can simultaneously exceed any prescribed bound. -/
theorem arbitrarily_large_lifts (m : ℕ) [NeZero m] (r s B : ℕ) :
    ∃ x y : ℕ, InP (x,y) ∧ B ≤ x ∧ B ≤ y ∧ x%m=r%m ∧ y%m=s%m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  let k := m*(B+1)
  let M := k+m
  have hM : 0 < M := by dsimp [M]; omega
  let _ : NeZero M := ⟨by omega⟩
  have big : B ≤ k := by dsimp [k]; nlinarith
  have dm : m ∣ M := ⟨B+2,by dsimp [M,k]; ring⟩
  have dk : m ∣ k := ⟨B+1,rfl⟩
  have lift (z : ℕ) : k + z%m < M := by have := Nat.mod_lt z hm; dsimp [M]; omega
  obtain ⟨x,y,mem,hx,hy⟩ := all_residue_pairs M ((k+r%m : ℕ) : ZMod M) ((k+s%m : ℕ) : ZMod M)
  have transfer (x z : ℕ) (h : (x : ZMod M) = ((k+z%m : ℕ) : ZMod M)) : B≤x ∧ x%m=z%m := by
    have eq : x%M=k+z%m := by simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (lift z)] using congrArg ZMod.val h
    refine ⟨by have := Nat.mod_le x M; omega,?_⟩
    rw [← Nat.mod_mod_of_dvd x dm,eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dk]
    simp
  exact ⟨x,y,mem,(transfer x r hx).1,(transfer y s hy).1,(transfer x r hx).2,(transfer y s hy).2⟩

end FibonacciPairResidues
#print axioms FibonacciPairResidues.all_residue_pairs

#print axioms FibonacciPairResidues.arbitrarily_large_lifts
