import SquarefreeCyclotomic
namespace UnitaryResearch.CyclotomicOrders
open Polynomial Finset UnitaryResearch.SquarefreeCyclotomic
set_option maxHeartbeats 1800000

theorem index {S : Finset ℕ} (good : ∀ r∈S,Nat.Prime r ∧ r≠2) {p : ℕ}
    (pp : p.Prime) (pd : p∣layer S) :
    ∃ t, t∣d S ∧ orderOf (2:ZMod p)=2*t ∧ (d S=t ∨ (p∈S ∧ d S=p*t)) := by
  letI : Fact p.Prime := ⟨pp⟩
  have rr := residue good
  have pn : p≠2 := by intro e; subst p; omega
  have root : (cyclotomic (2*d S) (ZMod p)).IsRoot 2 := by
    rw [IsRoot.def,←layer_cast good]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr pd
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

theorem seed {S : Finset ℕ} (good : ∀ r∈S,Nat.Prime r ∧ r≠2) {p : ℕ}
    (pp : p.Prime) (pd : p∣layer S) : p∣2^(d S)+1 := by
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨t,td,ord,_⟩ := index good pp pd
  have tp : 0<t := Nat.pos_of_dvd_of_pos td (positive good)
  have square : ((2:ZMod p)^t)^2=1 := by rw [←pow_mul,Nat.mul_comm t 2,←ord,pow_orderOf_eq_one]
  have neg := (sq_eq_one_iff.mp square).resolve_left (fun eq => by
    have dv := orderOf_dvd_of_pow_eq_one eq
    rw [ord] at dv
    have := Nat.le_of_dvd tp dv
    omega)
  have primeDiv : p∣2^t+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [neg]
    ring
  exact BinaryLayers.seed_lift (odd good) td primeDiv

theorem witness {S : Finset ℕ} (good : ∀ r∈S,Nat.Prime r ∧ r≠2) :
    ∃ p,p.Prime ∧ p%8=3 ∧ p∣layer S ∧ Odd ((layer S).factorization p) := by
  by_contra! no
  have res := residue good
  have comp := congrArg (fun x : ℕ => (x:ZMod 8)) (Nat.prod_primeFactors_pow_factorization (show layer S≠0 by omega))
  push_cast at comp
  have each p (hp : p∈(layer S).primeFactors) : (p:ZMod 8)^(layer S).factorization p=1 := by
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have pn : p≠2 := by intro e; subst p; omega
    rcases PrimitiveEight.residue pp pn (odd good) (seed good pp dv) with one|three
    · rw [←ZMod.natCast_mod p 8,one,Nat.cast_one,one_pow]
    · rcases Nat.even_or_odd ((layer S).factorization p) with ⟨k,hk⟩|od
      · rw [←ZMod.natCast_mod p 8,three,hk,←two_mul,pow_mul]
        change ((3:ZMod 8)^2)^k=1
        rw [show (3:ZMod 8)^2=1 by decide,one_pow]
      · exact (no p pp three dv od).elim
  rw [prod_congr rfl each,prod_const_one,←ZMod.natCast_mod (layer S) 8,res] at comp
  contradiction

#print axioms index
#print axioms witness
end UnitaryResearch.CyclotomicOrders
