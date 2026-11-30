import SemiprimePathBalance
/-! A finite rational checker for paths, with a monotone cutoff covering
all later powers-of-two exponents at every state. -/
namespace UnitaryResearch.SemiprimePathChecker
open Nat Finset UnitaryResearch.CofactorSemiprimeProgression
open UnitaryResearch.SemiprimePathBalance (contribution)
set_option maxHeartbeats 1600000

def jump (p j : ℕ) :=(1+p^(2^j))/2
def price (p j : ℕ) :=contribution (jump p j)
def viable (q : ℕ) : Bool :=decide (5<q ∧ q≠7 ∧ q.Prime)
def drop (lo g : ℚ) (p j : ℕ) : Bool :=
  let c:=core (jump p j)
  decide (6<4*c ∧ g*(4*(c:ℚ)) < lo*(4*(c:ℚ)-6))

inductive Feasible (lo hi : ℚ) : ℕ → ℚ → Prop
  | finish (p g) (low : lo≤g) (high : g<hi) : Feasible lo hi p g
  | more (p g j) (big : 5<p) (odd : Odd p) (ok : viable (jump p j)=true) (high : g<hi)
      (budget : 6<4*core (jump p j) →
        lo*(4*((core (jump p j)):ℚ)-6)≤g*(4*(core (jump p j):ℚ)))
      (later : Feasible lo hi (jump p j) (g*price p j)) : Feasible lo hi p g

def check (lo hi : ℚ) : ℕ→ℕ→ℚ→Bool
  | 0,_,g => decide (hi≤g)
  | f+1,p,g =>
    if hi≤g then true else if lo≤g then false else
      let visit j:= !viable (jump p j) || check lo hi f (jump p j) (g*price p j)
      drop lo g p 0 || (visit 0 && (drop lo g p 1 || (visit 1 && drop lo g p 2)))

theorem grow {p k j : ℕ} (big : 5<p) (odd : Odd p) (kj : k≤j) : core (jump p k)≤core (jump p j) :=by
  have eq (t : ℕ) : ordCompl[2] (p^(2^t)-1)=core (jump p t) :=by
    have od:=Nat.odd_iff.mp (show Odd (p^(2^t)) from odd.pow)
    have pos:=Nat.one_le_pow (2^t) p (by omega)
    have e : p^(2^t)-1=2*(jump p t-1) :=by unfold jump;omega
    rw [e];exact Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two
  have d:=Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one p (pow_dvd_pow 2 kj)) 2
  rw [eq k,eq j] at d
  apply Nat.le_of_dvd _ d
  apply Nat.ordCompl_pos
  have pg:=Nat.le_self_pow (by positivity : 2^j≠0) p
  unfold jump;omega

theorem excluded {lo hi g : ℚ} {p : ℕ} (depth : ℕ) (yes : check lo hi depth p g=true) :
    ¬Feasible lo hi p g :=by
  induction depth generalizing p g with
  | zero =>
    have high : hi≤g :=of_decide_eq_true yes
    intro possible;cases possible <;> linarith
  | succ f ih =>
    intro possible
    have high : g<hi :=by cases possible <;> assumption
    simp only [check,if_neg (not_le_of_gt high)] at yes
    by_cases low : lo≤g
    · simp [low] at yes
    simp only [if_neg low,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at yes
    cases possible with
    | finish _ _ enough _ => exact low enough
    | more _ _ j big odd valid _ budget next =>
      have blocked (k : ℕ) (kj : k≤j) (stop : drop lo g p k=true) : False :=by
        obtain ⟨room,gap⟩:=of_decide_eq_true stop
        have mono:=grow big odd kj
        have cost:=budget (by omega)
        have mq : (core (jump p k):ℚ)≤core (jump p j) :=by exact_mod_cast mono
        have mm:=mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr mq)
        nlinarith only [gap,cost,mm]
      rcases yes with done|⟨a,rest⟩
      · exact blocked 0 (Nat.zero_le _) done
      by_cases z : j=0
      · subst j
        rcases a with no|pass
        · simp [valid] at no
        · exact ih pass next
      rcases rest with done|⟨b,last⟩
      · exact blocked 1 (by omega) done
      by_cases o : j=1
      · subst j
        rcases b with no|pass
        · simp [valid] at no
        · exact ih pass next
      exact blocked 2 (by omega) last
#print axioms excluded
end UnitaryResearch.SemiprimePathChecker
