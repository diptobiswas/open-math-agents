import ResidualCover
/-! A finite certificate checker for all completions of a binary exponent.
The certificate only supplies cutoffs and divisibility witnesses. -/
namespace UnitaryResearch.ResidualState
open Finset
set_option maxHeartbeats 1600000

inductive Plan where
  | stop
  | slots (b : ℕ) (L : List (ℕ×ℕ))
  | branch (b h : ℕ) (L : List (ℕ×ℕ)) (kids : List (ℕ×Plan))

def next (N D q : ℕ) : ℕ×ℕ :=
  let a := N*q
  let b := D*(q+1)
  (a/a.gcd b,b/a.gcd b)

theorem nextState {S N D t U q} (st : State S N D t U) (hq : q∈S) (lo : ∀ r∈S,q≤r) :
    State (S.erase q) (next N D q).1 (next N D q).2 (q+1) (U*q) := by
  let a := N*q
  let b := D*(q+1)
  let g := a.gcd b
  have b0 : 0<b := Nat.mul_pos st.den (Nat.succ_pos q)
  have g0 : 0<g := Nat.gcd_pos_of_pos_right _ b0
  have e1 : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have e2 : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply descend st hq lo (Nat.coprime_div_gcd_div_gcd g0)
  · change 0<b/g
    exact Nat.div_pos (Nat.le_of_dvd b0 (Nat.gcd_dvd_right a b)) g0
  · change (a/g)*b=(b/g)*a
    calc (a/g)*b = (a/g)*(g*(b/g)) := congrArg ((a/g)*·) e2.symm
         _ = (b/g)*(g*(a/g)) := by ring
         _ = _ := by rw [e1]

def admissible (N D U q : ℕ) : Bool :=
  decide (Odd q ∧ IsPrimePow q ∧ U.Coprime q ∧ (U*q).Coprime (next N D q).2)

def child (kids : List (ℕ×Plan)) (q : ℕ) :=
  ((kids.find? (fun x => x.1==q)).map Prod.snd).getD Plan.stop

def check : ℕ → Plan → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_,_,_,_,_ => false
  | fuel+1,pl,N,D,t,U,acc,sol =>
    if ¬U.Coprime D ∨ N<D then true else
    if N=D then sol.contains acc else
    match pl with
    | .stop => false
    | .slots b L => decide (¬2^(b+1)∣N ∧ L.Pairwise (fun a c => a.1≠c.1) ∧ targets L D ∧ b<L.length)
    | .branch b h L kids =>
      decide (0<h ∧ ¬2^(b+1)∣N ∧ L.Pairwise (fun a c => a.1≠c.1) ∧ targets L D ∧
        w h^(b-L.length)*(L.map (fun x => w (lower h x))).prod<(N:ℚ)/D) &&
      (choices b h t L).all (fun q => !admissible N D U q ||
        check fuel (child kids q) (next N D q).1 (next N D q).2 (q+1) (U*q) (acc*q) sol)

theorem sufficient {fuel pl N D t U acc sol S} (st : State S N D t U)
    (valid : check fuel pl N D t U acc sol=true) : acc*bottom S∈sol := by
  induction fuel generalizing pl N D t U acc S with
  | zero => simp [check] at valid
  | succ k ih =>
    have tb : bottom S≤top S := prod_le_prod' (fun q _ => by omega : ∀ q∈S,q≤q+1)
    have nd : D≤N := by
      apply Nat.le_of_mul_le_mul_right _ (positive st)
      exact (Nat.mul_le_mul_left D tb).trans_eq st.eqn
    have good : ¬(¬U.Coprime D ∨ N<D) := by
      push Not
      exact ⟨clean st,nd⟩
    simp only [check,if_neg good] at valid
    split at valid
    next same =>
      have eq : top S=bottom S := Nat.eq_of_mul_eq_mul_left st.den (by simpa [same] using st.eqn)
      have no : S=∅ := by
        by_contra ne
        have lt : bottom S<top S := prod_lt_prod_of_nonempty
          (fun q hq => by have := (st.basic q hq).2.2; omega)
          (fun q hq => by omega : ∀ q∈S,q<q+1) (nonempty_iff_ne_empty.mpr ne)
        omega
      simpa [no,bottom] using List.contains_iff_mem.mp valid
    next ne =>
      cases pl with
      | stop => contradiction
      | slots b L =>
        obtain ⟨v,ds,tar,sz⟩ := of_decide_eq_true valid
        exact (too_many st v L ds tar sz).elim
      | branch b h L kids =>
        obtain ⟨gap,ok⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨h0,v,ds,tar,lt⟩ := of_decide_eq_true gap
        obtain ⟨r,hr,small⟩ := cutoff st h0 v L ds tar lt
        let q := S.min' ⟨r,hr⟩
        have mem : q∈S := min'_mem ..
        have lo : ∀ r∈S,q≤r := fun _ hr => min'_le _ _ hr
        have hf := st.floor q mem
        have upper := (lo r hr).trans_lt small
        have inside := choice_mem st v L ds tar mem upper
        have ns := nextState st mem lo
        have ad : admissible N D U q=true :=
          decide_eq_true ⟨(st.basic q mem).1,(st.basic q mem).2.1,st.past q mem,clean ns⟩
        have yes := List.all_eq_true.mp ok q inside
        simp only [ad,Bool.not_true,Bool.false_or] at yes
        have done := ih ns yes
        have bp : bottom S=q*bottom (S.erase q) := (mul_prod_erase S id mem).symm
        simpa only [bp,mul_assoc] using done

#print axioms sufficient
end UnitaryResearch.ResidualState
