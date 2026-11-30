import CofactorSmooth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
/-! Count the available odd prime factors after subtracting the shifts
of a prescribed set of small bases. -/
namespace UnitaryResearch.CofactorCapacity
open Nat Finset ArithmeticFunction UnitaryResearch.CofactorBalance UnitaryResearch.ComponentModel
open scoped ArithmeticFunction.Omega
set_option maxHeartbeats 1800000
theorem prod_omega {T : Finset ℕ} {f : ℕ→ℕ} (pos : ∀ p∈T,0<f p) :
    Ω (∏ p∈T,f p)=∑ p∈T,Ω (f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T out ih =>
    have pp p (h : p∈T) := pos p (mem_insert_of_mem h)
    rw [prod_insert out,sum_insert out,cardFactors_mul (pos x (mem_insert_self ..)).ne' (prod_pos pp).ne',ih pp]

theorem omega_le {u v : ℕ} (vp : 0<v) (dv : u∣v) : Ω u≤Ω v := by
  obtain ⟨w,eq⟩:=dv
  rw [eq] at vp ⊢
  rw [cardFactors_mul (by intro z;rw [z,zero_mul] at vp;omega) (by intro z;rw [z,mul_zero] at vp;omega)]
  omega

theorem outside {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈O n) (other : p≠3)
    (absent : p∉(cof n).primeFactors) : 1<oddShift n p := by
  have pp:=Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have ep:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase hp)
  have d : p∣X n p := dvd_pow_self _ (by omega)
  have seed:=d.trans (dvd_prod_of_mem (X n) hp)
  rw [decomposition hn] at seed
  have fi:=(pp.dvd_mul.mp seed).resolve_right (fun h => absent (Nat.mem_primeFactors.mpr ⟨pp,h,(positive n).ne'⟩))
  by_contra! lo
  have one : oddShift n p=1 := by have :=shift_pos n p;omega
  have pure : p∈CofactorBalance.pure n := mem_sdiff.mpr ⟨hp,fun m => (mem_filter.mp m).2 one⟩
  exact MersenneCore.absent pure (fun eq => other ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (eq ▸ d))) fi

def active (T : Finset ℕ) (v : ℕ→ℕ) := T.filter (fun p => v p≠0)
def shifted (p e : ℕ) := ordCompl[2] (1+p^e)
def mass (T : Finset ℕ) (v : ℕ→ℕ) := ∏ p∈T,p^v p
def used (T : Finset ℕ) (v : ℕ→ℕ) := ∏ p∈T,shifted p (v p)

theorem capacity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (prime : ∀ p∈T,p.Prime ∧ p≠2) (three : 3∈T) (cover : (cof n).primeFactors⊆T) :
    let v:ℕ→ℕ:=fun p => n.factorization p
    used T v∣mass T v ∧ n.primeFactors.card+Ω (used T v)≤1+(active T v).card+Ω (mass T v) := by
  let v:ℕ→ℕ:=fun p => n.factorization p
  let A:=active T v
  have sub : A⊆O n := by
    intro p hp
    obtain ⟨pt,ep⟩:=mem_filter.mp hp
    exact mem_erase.mpr ⟨(prime p pt).2,(show p∈n.factorization.support from Finsupp.mem_support_iff.mpr ep)⟩
  have size : (O n).card+1=n.primeFactors.card := Finset.card_erase_add_one (two hn)
  have part : (∏ p∈A,oddShift n p)=used T v := by
    apply prod_subset (filter_subset ..)
    intro p pt out
    have zero : v p=0 := by by_contra non;exact out (mem_filter.mpr ⟨pt,non⟩)
    change ordCompl[2] (1+p^(v p))=1
    rw [zero,pow_zero];decide +kernel
  have full : (∏ p∈(O n) \ A,oddShift n p)*used T v=cof n := by
    rw [←part];exact prod_sdiff sub
  have cd : cof n∣mass T v := by
    have le:=(Nat.factorization_le_iff_dvd (positive n).ne' hn.2.ne').mpr (CofactorPairModel.cof_dvd hn)
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (positive n).ne']
    exact (prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (le p))).trans (prod_dvd_prod_of_subset _ _ _ cover)
  have vp : 0 < mass T v := prod_pos (fun p h => pow_pos (prime p h).1.pos _)
  have dpos : 0<used T v := part ▸ prod_pos (fun p _ => shift_pos n p)
  have pos' p (_ : p∈(O n) \ A) := shift_pos n p
  have loc p (hp : p∈(O n) \ A) : 1≤Ω (oddShift n p) := by
    obtain ⟨op,out⟩:=mem_sdiff.mp hp
    have ex:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos (mem_of_mem_erase op)
    have away : p∉T := fun pt => out (mem_filter.mpr ⟨pt,by change n.factorization p≠0;omega⟩)
    exact cardFactors_pos_iff_one_lt.mpr (outside hn op (fun eq => away (eq ▸ three)) (fun h => away (cover h)))
  have cost:=omega_le vp cd
  rw [←full,cardFactors_mul (prod_pos pos').ne' dpos.ne',prod_omega pos'] at cost
  have cnt:=Finset.sum_le_sum loc
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at cnt
  change ((O n) \ A).card≤∑ p∈(O n) \ A,Ω (oddShift n p) at cnt
  have parts:=Finset.card_sdiff_add_card_eq_card sub
  exact ⟨((dvd_mul_left (used T v) _).trans (full ▸ cd)),by change n.primeFactors.card+Ω (used T v)≤1+A.card+Ω (mass T v);omega⟩
#print axioms capacity
end UnitaryResearch.CofactorCapacity
