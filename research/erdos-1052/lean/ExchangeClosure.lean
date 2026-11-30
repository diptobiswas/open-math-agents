import OneComponent

/-! Finite arithmetic certificates for the entire one-component forward closure
of the five classical unitary perfect numbers. -/
namespace UnitaryResearch.ExchangeClosure
open UnitaryResearch.OneComponent

theorem data_of_move {n v : ℕ} (h : Move n v) :
    n.factorization h.p=h.e ∧ v=n*h.p^h.s*h.q^h.f ∧ (h.q^h.f).Coprime n := by
  obtain ⟨p,q,e,s,f,m,pp,qp,ep,sp,fp,mp,pc,fresh,rfl,rfl⟩ := h
  dsimp
  have no := pp.coprime_iff_not_dvd.mp pc
  refine ⟨?_,?_,(qp.coprime_iff_not_dvd.mpr fresh).pow_left f⟩
  · rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) mp.ne',Finsupp.add_apply,
        Nat.factorization_pow_self pp,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
  · rw [pow_add]; ring

def pairs : List (ℕ × ℕ) := [(2,1),(2,2),(3,1)]

def candidate (n : ℕ) (row : ℕ × ℕ) : List ℕ :=
  let p := row.1
  let s := row.2
  let numerator := p^(n.factorization p + s)+1
  let denominator := p^s-1
  let y := numerator / denominator
  if denominator*y=numerator ∧ y.Coprime n then [n*p^s*y] else []

def options (n : ℕ) := pairs.flatMap (candidate n)

theorem in_options {n v : ℕ} (h : Move n v) (hn : Erdos1052.IsUnitaryPerfect n)
    (hv : Erdos1052.IsUnitaryPerfect v) : v∈options n := by
  obtain ⟨expo,eq,cop⟩ := data_of_move h
  have balance := equation h hn hv
  have bounds := shape h.pp h.sp balance
  have mem : (h.p,h.s) ∈ pairs := by
    rcases bounds with ⟨a,b|b⟩|⟨a,b⟩ <;> simp [pairs,a,b]
  have big := Nat.one_lt_pow (n:=h.s) h.sp.ne' h.pp.one_lt
  have y : (h.p^(n.factorization h.p+h.s)+1)/(h.p^h.s-1)=h.q^h.f := by
    rw [expo,←balance,Nat.mul_div_cancel_left _ (show 0<h.p^h.s-1 by omega)]
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,?_⟩
  rw [expo] at y
  simp only [candidate,expo,y]
  rw [if_pos ⟨balance,cop⟩,List.mem_singleton]
  exact eq

def classicalSet : Finset ℕ := {6,60,90,87360,146361946186458562560000}

private theorem first : options 6 = [60,90] := by decide +kernel
private theorem second : options 60 = [] := by decide +kernel
private theorem third : options 90 = [] := by decide +kernel
private theorem fourth : options 87360 = [] := by decide +kernel

/- The large integer has binary exponent 18 and ternary exponent 1. Prove
these locally so evaluation never enumerates all its prime factors. -/
private theorem last : options 146361946186458562560000 = [] := by
  have two : (146361946186458562560000:ℕ).factorization 2=18 := by
    apply le_antisymm
    · by_contra! h
      have := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (146361946186458562560000:ℕ)≠0)).mpr (show 19≤_ from h)
      exact (by decide : ¬(2^19:ℕ)∣146361946186458562560000) this
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have three : (146361946186458562560000:ℕ).factorization 3=1 := by
    apply le_antisymm
    · by_contra! h
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (146361946186458562560000:ℕ)≠0)).mpr (show 2≤_ from h)
      exact (by decide : ¬(3^2:ℕ)∣146361946186458562560000) this
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  simp only [options,pairs,List.flatMap_cons,List.flatMap_nil,candidate,two,three]
  decide +kernel

theorem classical_moves {n v : ℕ} (h : Move n v) (hn : Erdos1052.IsUnitaryPerfect n)
    (hv : Erdos1052.IsUnitaryPerfect v) (known : n∈classicalSet) :
    n=6 ∧ (v=60 ∨ v=90) := by
  have opt := in_options h hn hv
  simp only [classicalSet,Finset.mem_insert,Finset.mem_singleton] at known
  rcases known with rfl|rfl|rfl|rfl|rfl
  · simpa [first] using opt
  · simp [second] at opt
  · simp [third] at opt
  · simp [fourth] at opt
  · simp [last] at opt

#print axioms in_options
#print axioms classical_moves
end UnitaryResearch.ExchangeClosure
