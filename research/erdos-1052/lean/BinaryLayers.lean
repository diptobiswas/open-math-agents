import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import ThreeAdic

/-! Prime factors forced by the binary exponent of a unitary perfect number.
The primitive prime-power construction and injection below adapt the project's
special case for a sole repeated odd component 3^5. The present statements apply
to every unitary perfect number with odd binary exponent. Source of the construction:
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.lean at commit 088c0aacb2f778d8dad319f454b785e4f8222106.
-/
namespace UnitaryResearch.BinaryLayers
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1
theorem seed_lift {a d r : ℕ} (od : Odd a) (da : d∣a) (initial : r∣2^d+1) : r∣2^a+1 := by
  obtain ⟨k,hk⟩ := da
  have odd_k : Odd k := (Nat.odd_mul.mp (hk ▸ od)).2
  have lift : 2^d+1∣2^a+1 := by
    rw [hk,pow_mul]
    simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow (2^d) 1
  exact initial.trans lift

theorem factor_two_mod_three {N : ℕ} (re : N%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 3)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have poss := no p pp dvd
    have skip : p%3≠0 := by
      intro zero
      have d := (dvd_of_mod_eq_zero zero).trans dvd
      have congr := Nat.mod_eq_zero_of_dvd d
      omega
    have rem : p%3=1 := by omega
    have pc : (p:ZMod 3)=1 := by
      rw [←ZMod.natCast_mod p 3,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have impossible : (2:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,re,ZMod.val_one] using val
  omega

theorem primitive_layer {r j : ℕ} (rp : r.Prime) (odd : Odd r) (large : 5≤r)
    (r3 : r%3=2) (pos : 0<j) :
    ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q%3=2 ∧ q∣2^(r^j)+1 ∧ orderOf (-(2:ZMod q))=r^j := by
  let k := r^(j-1)
  let x := 2^k
  have ke : r^j=k*r := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := odd.pow
  have ordLift : x+1∣x^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩ := ordLift
  have geom : (Q:ℤ)=∑ i∈range r, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum := geom_sum_mul_neg (-(x:ℤ)) r
    rw [odd.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^r+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum]
    linarith
  have x3 : (x:ZMod 3)=-1 := by
    dsimp [x]
    rw [Nat.cast_pow]
    change (2:ZMod 3)^k=-1
    rw [show (2:ZMod 3)=-1 by decide,ko.neg_pow,one_pow]
  have Q3 : Q%3=2 := by
    have mod3 := congrArg (fun v : ℤ => (v:ZMod 3)) geom
    push_cast at mod3
    rw [x3,neg_neg] at mod3
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at mod3
    have vals := congrArg ZMod.val mod3
    simpa only [ZMod.val_natCast,r3] using vals
  obtain ⟨q,qp,dq,modq⟩ := factor_two_mod_three Q3
  have facall : q∣x^r+1 := fac ▸ dvd_mul_of_dvd_right dq _
  have whole : q∣2^(r^j)+1 := by rw [ke,pow_mul];exact facall
  have qlarge : 5≤q := by
    have q2 : q≠2 := by
      intro same
      subst q
      have even : Even (2^(r^j)+1) := even_iff_two_dvd.mpr whole
      have modpow := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (pow_ne_zero j rp.ne_zero))
      have par : (2^(r^j)+1)%2=1 := by
        rw [Nat.add_mod,modpow]
      exact (by omega : ¬(2^(r^j)+1)%2=0) (Nat.even_iff.mp even)
    have two := qp.two_le
    omega
  have fresh : ¬q∣x+1 := by
    intro h
    have modq' := congrArg (fun v : ℤ => (v:ZMod q)) geom
    push_cast at modq'
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dq
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e
    have one : -(x:ZMod q)=1 := by linear_combination -e
    rw [zero,one] at modq'
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at modq'
    have qr := (prime_dvd_prime_iff_eq qp rp).mp ((ZMod.natCast_eq_zero_iff _ _).mp modq'.symm)
    subst q
    let : Fact r.Prime := ⟨rp⟩
    have fixed (s : ℕ) : (2:ZMod r)^(r^s)=2 := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have xx : (x:ZMod r)=2 := by simpa only [x,k,Nat.cast_pow,Nat.cast_ofNat] using fixed (j-1)
    rw [xx] at one
    have z3 : (3:ZMod r)=0 := by linear_combination -one
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp z3
    have le := Nat.le_of_dvd (by decide : 0<3) d
    omega
  let : Fact q.Prime := ⟨qp⟩
  have yes : (-(2:ZMod q))^(r^j)=1 := by
    rw [(odd.pow : Odd (r^j)).neg_pow]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
    push_cast at z
    linear_combination -z
  have nope : (-(2:ZMod q))^k≠1 := by
    intro e
    rw [ko.neg_pow] at e
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [x]
    push_cast
    linear_combination -e
  obtain ⟨t,tj,te⟩ := (Nat.dvd_prime_pow rp).mp (orderOf_dvd_of_pow_eq_one yes)
  have teq : t=j := by
    by_contra ne
    have order : orderOf (-(2:ZMod q))∣k := by
      rw [te]
      exact pow_dvd_pow _ (by omega)
    exact nope (orderOf_dvd_iff_pow_eq_one.mp order)
  exact ⟨q,qp,qlarge,modq,whole,by simpa [teq] using te⟩


theorem two_mem {n : ℕ} (h : Odd (n.factorization 2)) : 2 ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact h.pos.ne'

theorem binary_layer_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) :
    (∑ r ∈ (n.factorization 2).primeFactors.filter (fun r => r % 3 = 2),
      (n.factorization 2).factorization r) ≤
    ((n.primeFactors.erase 2).filter (fun q => q % 3 = 2)).card := by
  let a := n.factorization 2
  let R := a.primeFactors.filter (fun r => r % 3 = 2)
  let Z := (n.primeFactors.erase 2).filter (fun q => q % 3 = 2)
  have binary : 2 ^ a + 1 ∣ 2 * n := by
    obtain ⟨pos,id⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod pos.ne'] at id
    rw [← id, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem odd)
  let D := R.sigma (fun r=>Icc 1 (a.factorization r))
  have a0 : a≠0 := by obtain ⟨s,hs⟩ := odd;omega
  have data {x : Σ (_ : ℕ), ℕ} (mem : x∈D) :
      x.1.Prime ∧ Odd x.1 ∧ 5≤x.1 ∧ x.1%3=2 ∧ 0<x.2 ∧ x.1^x.2∣a := by
    obtain ⟨hr,hj⟩ := mem_sigma.mp mem
    obtain ⟨r,modr⟩ := mem_filter.mp hr
    obtain ⟨pr,div,_⟩ := mem_primeFactors.mp r
    have od : Odd x.1 := odd.of_dvd_nat div
    have large : 5≤x.1 := by have := pr.two_le;have := Nat.odd_iff.mp od;omega
    exact ⟨pr,od,large,modr,(mem_Icc.mp hj).1,(pr.pow_dvd_iff_le_factorization a0).mpr (mem_Icc.mp hj).2⟩
  have supply (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      ∃ q∈Z, orderOf (-(2:ZMod q))=x.1^x.2 := by
    obtain ⟨pr,od,lr,rm,jp,div⟩ := data mem
    obtain ⟨q,qp,lq,qm,seed_dvd,ord⟩ := primitive_layer pr od lr rm jp
    have hpow := seed_lift odd div seed_dvd
    have dn : q ∣ n := (qp.dvd_mul.mp (hpow.trans binary)).resolve_left (by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega)
    have mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,dn,hn.2.ne'⟩
    exact ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem⟩,qm⟩,ord⟩
  let q (x : Σ (_ : ℕ), ℕ) := if h:x∈D then Classical.choose (supply x h) else 0
  have specs (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      q x∈Z ∧ orderOf (-(2:ZMod (q x)))=x.1^x.2 := by
    have same : q x=Classical.choose (supply x mem) := by simp only [q,dif_pos mem]
    rw [same]
    exact Classical.choose_spec (supply x mem)
  have inj : Set.InjOn q D := by
    rintro ⟨r,i⟩ hx ⟨s,j⟩ hy eq
    have rp := (data hx).1
    have sp := (data hy).1
    have ip := (data hx).2.2.2.2.1
    have h := (specs _ hx).2
    rw [eq,(specs _ hy).2] at h
    change s^j=r^i at h
    have rd : r∣s^j := h ▸ dvd_pow_self r ip.ne'
    have rs := (prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow rd)
    change r=s at rs
    subst s
    have ex : j=i := (pow_right_injective₀ rp.pos rp.ne_one) h
    subst j
    rfl
  have cards : D.card≤Z.card := Finset.card_le_card_of_injOn q (fun x hx => (specs x hx).1) inj
  have sum_card : D.card=∑ r∈R,a.factorization r := by
    simp only [D,Finset.card_sigma,Nat.card_Icc,Nat.add_sub_cancel]
  rw [sum_card] at cards
  exact cards


/-- An odd binary exponent cannot contain many factors 2 mod 3 (with multiplicity)
unless n has a high power of 3 or many odd primes 2 mod 3 with even exponent. -/
theorem binary_layer_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) :
    (∑ r ∈ (n.factorization 2).primeFactors.filter (fun r => r % 3 = 2),
      (n.factorization 2).factorization r) + (n.factorization 2).factorization 3 + 1
      ≤ n.factorization 3 +
        ((n.primeFactors.erase 2).filter (fun q => q % 3 = 2 ∧ Even (n.factorization q))).card := by
  classical
  let a := n.factorization 2
  let A := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  let Z := (n.primeFactors.erase 2).filter (fun q => q % 3 = 2)
  let E := (n.primeFactors.erase 2).filter (fun q => q % 3 = 2 ∧ Even (n.factorization q))
  let w (q : ℕ) := (q + 1).factorization 3 + (n.factorization q).factorization 3
  have binary_mem : 2 ∈ A := Finset.mem_filter.mpr ⟨two_mem odd, rfl, odd⟩
  have w_two : w 2 = 1 + a.factorization 3 := by
    change (3 : ℕ).factorization 3 + _ = _
    rw [Nat.Prime.factorization_self Nat.prime_three]
  have small : (A.erase 2).card ≤ ∑ q ∈ A.erase 2, w q := by
    calc
      _ = ∑ _q ∈ A.erase 2, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        have modq := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.1
        have dvd : 3 ∣ q + 1 := by omega
        have val : 0 < (q + 1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (by omega) dvd
        dsimp [w]
        omega
  have split := Finset.sum_erase_add A w binary_mem
  have total : n.factorization 3 = ∑ q ∈ A, w q := UnitaryResearch.three_balance hn
  rw [w_two, ← total] at split
  have sub : Z ⊆ (A.erase 2) ∪ E := by
    intro p hp
    obtain ⟨hpz,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hpz
    rcases Nat.even_or_odd (n.factorization p) with he | ho
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpz,hm,he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨mem,hm,ho⟩⟩)
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le (A.erase 2) E)
  have bound := binary_layer_count hn odd
  change (∑ r ∈ a.primeFactors.filter (fun r => r % 3 = 2), a.factorization r) ≤ Z.card at bound
  change (∑ r ∈ a.primeFactors.filter (fun r => r % 3 = 2), a.factorization r) +
    a.factorization 3 + 1 ≤ n.factorization 3 + E.card
  omega


/-- In the odd-binary-exponent branch with exactly one factor of three, each
occurrence of 5 in the binary exponent forces a distinct odd prime with even exponent. -/
theorem five_exponent_forces_even_components {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (one_three : n.factorization 3 = 1) :
    (n.factorization 2).factorization 5 ≤
      ((n.primeFactors.erase 2).filter (fun q => q % 3 = 2 ∧ Even (n.factorization q))).card := by
  classical
  let a := n.factorization 2
  let R := a.primeFactors.filter (fun r => r % 3 = 2)
  have sub : a.factorization 5 ≤ ∑ r ∈ R, a.factorization r := by
    by_cases h : a.factorization 5 = 0
    · simp [h]
    · have mem : 5 ∈ a.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact h
      exact Finset.single_le_sum (f := fun r => a.factorization r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨mem, by decide⟩ : 5 ∈ R)
  have total := binary_layer_budget hn odd
  rw [one_three] at total
  change (∑ r ∈ R, a.factorization r) + a.factorization 3 + 1 ≤ 1 + _ at total
  change a.factorization 5 ≤ _
  omega

#print axioms five_exponent_forces_even_components


theorem even_of_binary_uses_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (h3 : n.factorization 3 = 1)
    (hq : q ∈ n.primeFactors) (n2 : q ≠ 2) (qm : q % 3 = 2) :
    Even (n.factorization q) := by
  obtain ⟨x,⟨_,_,_,rest⟩,_⟩ := UnitaryResearch.single_three_classification hn h3
  have bin := (UnitaryResearch.three_hit 2 _ odd.pos.ne').mpr ⟨rfl,odd⟩
  have hx : x = 2 := by
    by_contra h
    have := rest 2 (two_mem odd) (by decide) (Ne.symm h)
    omega
  subst x
  have powq := rest q hq (by rintro rfl; contradiction) n2
  rcases Nat.even_or_odd (n.factorization q) with even | od
  · exact even
  · have hit := (UnitaryResearch.three_hit q _ od.pos.ne').mpr ⟨qm,od⟩
    omega

/-- Each full prime-power component of a from a prime r congruent to 2 modulo 3
divides q-1 for some prime q that occurs to even exponent in n. -/
theorem component_divides_predecessor {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (one_three : n.factorization 3 = 1)
    (hr : r ∈ (n.factorization 2).primeFactors) (rm : r % 3 = 2) :
    ∃ q ∈ n.primeFactors, 5 ≤ q ∧ q % 3 = 2 ∧ Even (n.factorization q) ∧
      r ^ (n.factorization 2).factorization r ∣ q - 1 := by
  let a := n.factorization 2
  have pr := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have or := odd.of_dvd_nat rd
  have big : 5 ≤ r := by have := pr.two_le; have := Nat.odd_iff.mp or; omega
  have jpos := pr.factorization_pos_of_dvd odd.pos.ne' rd
  obtain ⟨q,pq,large,res,div,ord⟩ := primitive_layer pr or big rm jpos
  have lift := seed_lift odd (pr.pow_dvd_iff_le_factorization odd.pos.ne' |>.mpr le_rfl) div
  have dvd : 2 ^ a + 1 ∣ 2 * n := by
    rw [← UnitaryResearch.unitary_product hn, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem odd)
  have dn := (pq.dvd_mul.mp (lift.trans dvd)).resolve_left (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)
  have mem := Nat.mem_primeFactors.mpr ⟨pq,dn,hn.2.ne'⟩
  refine ⟨q,mem,large,res,even_of_binary_uses_three hn odd one_three mem (by omega) res,?_⟩
  let : Fact q.Prime := ⟨pq⟩
  have nz : -(2 : ZMod q) ≠ 0 := by
    rw [neg_ne_zero]
    intro zz
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp zz
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one nz

/-- Explicit bound independent of the number and sizes of all other odd prime powers. -/
theorem binary_dvd_factorial {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (one_three : n.factorization 3 = 1)
    (res : ∀ r ∈ (n.factorization 2).primeFactors, r % 3 = 2)
    (cap : ∀ q ∈ n.primeFactors, 5 ≤ q → q % 3 = 2 → Even (n.factorization q) → q ≤ B) :
    n.factorization 2 ∣ B.factorial := by
  rw [← Nat.factorization_le_iff_dvd odd.pos.ne' (Nat.factorial_pos B).ne']
  intro r
  by_cases hr : r ∈ (n.factorization 2).primeFactors
  · obtain ⟨q,hq,big,qm,qe,div⟩ := component_divides_predecessor hn odd one_three hr (res r hr)
    have le := cap q hq big qm qe
    exact ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization
      (Nat.factorial_pos B).ne').mp (div.trans (Nat.dvd_factorial (by omega) (by omega)))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr
    simp [hr]

/-- Finiteness without bounding the simple primes or the primes congruent to 1 modulo 3. -/
theorem finite_binary_family (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Odd (n.factorization 2) ∧ n.factorization 3 = 1 ∧
      (∀ r ∈ (n.factorization 2).primeFactors, r % 3 = 2) ∧
      (∀ q ∈ n.primeFactors, 5 ≤ q → q % 3 = 2 → Even (n.factorization q) → q ≤ B)}.Finite := by
  refine ((Set.finite_Iic (B.factorial + 2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
  rintro n ⟨hn,odd,b,res,cap⟩
  have bound := Nat.le_of_dvd (Nat.factorial_pos B) (binary_dvd_factorial hn odd b res cap)
  have cnt := card_primeFactors_le hn
  rw [← Nat.factorization_def _ Nat.prime_two] at cnt
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩

#print axioms component_divides_predecessor
#print axioms finite_binary_family

#print axioms binary_layer_budget

#print axioms binary_layer_count
end UnitaryResearch.BinaryLayers
