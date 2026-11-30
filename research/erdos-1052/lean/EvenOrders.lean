import EvenCyclotomic
namespace UnitaryResearch.EvenOrders
open UnitaryResearch.EvenCyclotomic Polynomial Finset UnitaryResearch.SquarefreeCyclotomic
set_option maxHeartbeats 1800000

theorem index {b : ℕ} (large : 2≤b) (ev : Even b) {S : Finset ℕ} (good : ∀ r∈S,Nat.Prime r ∧ r≠2) {p : ℕ}
    (pp : p.Prime) (pd : p∣block b S) :
    ∃ t, t∣d S ∧ orderOf (b:ZMod p)=2*t ∧ (d S=t ∨ (p∈S ∧ d S=p*t)) := by
  letI : Fact p.Prime := ⟨pp⟩
  have root : (cyclotomic (2*d S) (ZMod p)).IsRoot (b:ZMod p) := by
    rw [IsRoot.def,←cast_block large]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr pd
  have pn : p≠2 := by
    rintro rfl
    have zero : (b:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp ev)
    rw [IsRoot.def,zero,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by have := positive good; omega)] at root
    exact one_ne_zero root
  have no2 : ¬p∣2 := fun f => pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp f)
  by_cases mem : p∈S
  · let T:=S.erase p
    have rest r (h : r∈T) := good r (mem_of_mem_erase h)
    have eq : d S=p*d T := by simpa only [d,T,id_eq,mul_comm] using (prod_erase_mul (s:=S) (f:=id) mem).symm
    have skip : ¬p∣d T := by
      intro dv
      have m : p∈(d T).primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dv,(positive rest).ne'⟩
      rw [factors rest] at m
      exact notMem_erase p S m
    have reg : ¬p∣2*d T := fun f => (pp.dvd_mul.mp f).elim no2 skip
    letI : NeZero ((2*d T:ℕ):ZMod p) := ⟨fun h => reg ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
    have repr : 2*d S=p^1*(2*d T) := by rw [eq,pow_one]; ring
    rw [repr] at root
    have prim := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m:=2*d T) (p:=p) (k:=1)).mp root
    exact ⟨d T,eq ▸ dvd_mul_left _ _,prim.eq_orderOf.symm,Or.inr ⟨mem,eq⟩⟩
  · have away : ¬p∣2*d S := fun h => (pp.dvd_mul.mp h).elim no2
      (fun dv => mem (factors good ▸ Nat.mem_primeFactors.mpr ⟨pp,dv,(positive good).ne'⟩))
    letI : NeZero ((2*d S:ℕ):ZMod p) := ⟨fun h => away ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
    exact ⟨d S,dvd_rfl,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm,Or.inl rfl⟩

theorem lift {a d r b : ℕ} (od : Odd a) (da : d∣a) (initial : r∣b^d+1) : r∣b^a+1 := by
  obtain ⟨k,hk⟩ := da
  have odd_k : Odd k := (Nat.odd_mul.mp (hk ▸ od)).2
  apply initial.trans
  rw [hk,pow_mul]
  simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow (b^d) 1

theorem seed {b : ℕ} (large : 2≤b) (ev : Even b) {S : Finset ℕ} (good : ∀ r∈S,Nat.Prime r ∧ r≠2) {p : ℕ}
    (pp : p.Prime) (pd : p∣block b S) : p∣b^(d S)+1 := by
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨t,td,ord,_⟩ := index large ev good pp pd
  have tp : 0<t := Nat.pos_of_dvd_of_pos td (positive good)
  have square : ((b:ZMod p)^t)^2=1 := by rw [←pow_mul,Nat.mul_comm t 2,←ord,pow_orderOf_eq_one]
  have neg := (sq_eq_one_iff.mp square).resolve_left (fun eq => by
    have dv := orderOf_dvd_of_pow_eq_one eq
    rw [ord] at dv
    have := Nat.le_of_dvd tp dv
    omega)
  have primeDiv : p∣b^t+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [neg]
    ring
  exact lift (odd good) td primeDiv


def witnesses (b m : ℕ) := (b^m+1).primeFactors.filter (fun p => p%(2*b)≠1)
noncomputable def half (b p : ℕ):=orderOf (b:ZMod p)/2

theorem count {b m : ℕ} (large : 2≤b) (ev : Even b) (od : Odd m) :
    2^m.primeFactors.card≤(witnesses b m).card+((witnesses b m)∩m.primeFactors).card := by
  let A:=m.primeFactors
  let P:=witnesses b m
  let E:=P∩A
  let f (p : ℕ):=(half b p).primeFactors
  let g (p : ℕ):=(p*half b p).primeFactors
  have sub : A.powerset⊆P.image f ∪ E.image g := by
    intro S hS
    have inc := mem_powerset.mp hS
    have good p (hp : p∈S) : p.Prime ∧ p≠2 := ⟨Nat.prime_of_mem_primeFactors (inc hp),
      fun eq => od.not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors (inc hp))⟩
    have dd : d S∣m := (prod_dvd_prod_of_subset S A id inc).trans (Nat.prod_primeFactors_dvd m)
    obtain ⟨p,pf,pm⟩ := not_one large ev good
    obtain ⟨pr,pd,_⟩:=Nat.mem_primeFactors.mp pf
    have whole := lift od dd (seed large ev good pr pd)
    have hp : p∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,whole,by positivity⟩,pm⟩
    obtain ⟨t,_,order,choice⟩ := index large ev good pr pd
    have horder : half b p=t := by unfold half; rw [order]; omega
    rcases choice with pure|⟨ps,impure⟩
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,by change (half b p).primeFactors=S; rw [horder,←pure,factors good]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,inc ps⟩,
        by change (p*half b p).primeFactors=S; rw [horder,←impure,factors good]⟩)
  have card := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  simpa only [card_powerset] using card

#print axioms count
end UnitaryResearch.EvenOrders
