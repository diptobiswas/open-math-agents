import SemiprimeIntegerDecision
/-! Soundness of the integer path checker. -/
namespace UnitaryResearch.SemiprimeIntegerPath
open Nat UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimePathChecker
set_option maxHeartbeats 1600000

theorem sound {N D : ℕ} (dp : 0<D) (f p a b : ℕ) (bp : 0<b)
    (yes : quick N D f p a b=true) :
    ¬Feasible ((699/700)*((N:ℚ)/D)) ((N:ℚ)/D) p ((a:ℚ)/b) :=by
  induction f generalizing p a b with
  | zero =>
    have high : (N:ℚ)/D≤(a:ℚ)/b :=(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast (of_decide_eq_true yes : N*b≤a*D))
    intro real;cases real <;> linarith
  | succ f ih =>
    intro real
    have hi : (a:ℚ)/b<(N:ℚ)/D :=by cases real <;> assumption
    have ihn : ¬N*b≤a*D :=by
      have t:=(div_lt_div_iff₀ (by positivity) (by positivity)).mp hi
      exact not_le.mpr (by exact_mod_cast t)
    have lr : (699/700:ℚ)*((N:ℚ)/D)=((699*N:ℕ):ℚ)/((700*D:ℕ):ℚ) :=by push_cast;ring
    simp only [quick,if_neg ihn] at yes
    by_cases small : 699*N*b≤a*(700*D)
    · simp [small] at yes
    simp only [if_neg small,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at yes
    have gl : (a:ℚ)/b<(699/700)*((N:ℚ)/D) :=by
      rw [lr];apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      exact_mod_cast (Nat.lt_of_not_ge small)
    cases real with
    | finish _ _ enough _ => exact (not_le_of_gt gl) enough
    | more _ _ j big odd valid _ budget later =>
      let q:=jump p j
      have qg : 5<q :=(of_decide_eq_true valid).1
      have blocked (k) (kj : k≤j) (s : stop N D a b p k=true) : False :=by
        let c:=strip 32 (jump p k-1)
        obtain ⟨room,gap⟩:=of_decide_eq_true s
        change 6<4*c at room
        change a*(4*c)*(700*D)<(699*N)*b*(4*c-6) at gap
        have pg:=Nat.le_self_pow (by positivity : 2^k≠0) p
        have cp : 0<jump p k-1 :=by unfold jump;omega
        have mono : c≤core q :=(strip_le 32 _ cp).trans (SemiprimePathChecker.grow big odd kj)
        have m:=budget (by change 6<4*core q;omega)
        rw [lr] at m
        have gc : (a:ℚ)*(4*c)*(700*D)<(699*N)*b*(4*(c:ℚ)-6) :=by
          have v : ((4*c-6:ℕ):ℚ)=4*(c:ℚ)-6 :=by rw [Nat.cast_sub (by omega)];push_cast;rfl
          have z : (a:ℚ)*(4*c)*(700*D)<(699*N)*b*((4*c-6:ℕ):ℚ) :=by exact_mod_cast gap
          rwa [v] at z
        have gq : ((a:ℚ)/b)*(4*c) < (((699*N:ℕ):ℚ)/((700*D:ℕ):ℚ))*(4*(c:ℚ)-6) :=by
          push_cast;field_simp;linarith only [gc]
        have mm:=mul_nonneg (sub_nonneg.mpr gl.le) (sub_nonneg.mpr (by exact_mod_cast mono : (c:ℚ)≤core q))
        rw [lr] at mm
        change _≤((a:ℚ)/b)*(4*(core q:ℚ)) at m
        nlinarith only [gq,mm,m]
      have cont (pass : quick N D f q (a*(2*q)) (b*(2*q-1))=true) : False :=by
        have qp : 0<2*q-1 :=by omega
        have eq : (a:ℚ)/b*price p j=((a*(2*q):ℕ):ℚ)/((b*(2*q-1):ℕ):ℚ) :=by
          change (a:ℚ)/b*UnitaryResearch.SemiprimePrice.price (q-1)=_
          unfold UnitaryResearch.SemiprimePrice.price
          push_cast [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub (by omega : 1≤2*q)]
          have qq : (5:ℚ)<q :=by exact_mod_cast qg
          have pos : (0:ℚ)<2*(q:ℚ)-1 :=by linarith only [qq]
          have re : 2*((q:ℚ)-1)+1=2*q-1 :=by ring
          rw [re];field_simp;ring
        exact ih q _ _ (Nat.mul_pos bp qp) pass (eq ▸ later)
      rcases yes with done|⟨zero,rest⟩
      · exact blocked 0 (Nat.zero_le _) done
      by_cases z : j=0
      · subst j
        exact cont (zero.resolve_left (by simp [valid]))
      rcases rest with done|⟨one,last⟩
      · exact blocked 1 (by omega) done
      by_cases z : j=1
      · subst j;exact cont (one.resolve_left (by simp [valid]))
      exact blocked 2 (by omega) last

#print axioms sound
end UnitaryResearch.SemiprimeIntegerPath
