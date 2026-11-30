import OMAStatements.S_oeis_a192393

/-! Formal implication for the A192393 refutation.
The hypothesis is an ordinary lower bound for prime counts in square-root
windows at arbitrarily large semiprime endpoints. The paper proves it from
Zaccagnini's published mean-square estimate. -/
namespace A192393Transfer
open OMA.S_oeis_a192393 Filter Real
open scoped Topology

noncomputable def window (s : ℕ) : ℕ := by
  classical
  exact ((Finset.range s).filter (fun (p : ℕ) => p.Prime ∧ (s:ℝ)-Real.sqrt s ≤ (p:ℝ))).card

theorem rank {s : ℕ} (hs : Semiprime s) :
    ∃ n, semi n = s ∧ n ≤ s ∧ a n = window s := by
  classical
  have zero : ¬ Semiprime 0 := by
    rintro ⟨p,q,hp,hq,h⟩;have := hp.pos;have := hq.pos;nlinarith
  have bound (m : ℕ) : Nat.count Semiprime (m+1) ≤ m := by
    induction m with
    | zero => simp [Nat.count_succ,zero]
    | succ m ih => rw [Nat.count_succ];split <;> omega
  have sPos : 0<s := Nat.pos_of_ne_zero (fun h => zero (h ▸ hs))
  let n := Nat.count Semiprime s + 1
  have sn : semi n = s := by simpa [semi,n] using Nat.nth_count hs
  refine ⟨n,sn,?_,?_⟩
  · have b := bound (s-1)
    rw [Nat.sub_add_cancel sPos] at b
    dsimp [n];omega
  · unfold a window;rw [sn]

theorem refute_of_rich_windows (C : ℝ) (hC : 0<C)
    (rich : ∀ B : ℕ, ∃ s : ℕ, B ≤ s ∧ Semiprime s ∧
      Real.sqrt s ≤ C * Real.log s * (window s : ℝ)) :
    ¬ (type_of% @OMA.S_oeis_a192393.main) := by
  intro conv
  let D (n : ℕ) := Real.sqrt ((n:ℝ)*Real.log (Real.log n)/Real.log n^3)
  let w (n : ℕ) := Real.sqrt (Real.log (Real.log n)/Real.log n)
  have logarithm : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have wzero : Tendsto w atTop (𝓝 0) := by
    simpa [w,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (ratio.comp logarithm)
  have big : ∀ᶠ n : ℕ in atTop, Real.exp 2 ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have logbig : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n:ℝ) := logarithm.eventually_gt_atTop 1
  have low := wzero.eventually_lt_const (by positivity : 0 < 1/(2*C))
  change Tendsto (fun n => (a n : ℝ)/D n) atTop (𝓝 1) at conv
  have upper := conv.eventually_lt_const one_lt_two
  obtain ⟨N,good⟩ := eventually_atTop.mp (((big.and logbig).and low).and upper)
  obtain ⟨s,bs,hs,ws⟩ := rich ((Finset.range N).sup semi+1)
  obtain ⟨n,sn,ns,en⟩ := rank hs
  have ni : N≤n := by
    by_contra! bad
    have q := Finset.le_sup (f:=semi) (Finset.mem_range.mpr bad)
    omega
  obtain ⟨⟨⟨ne,lg⟩,wt⟩,up⟩ := good n ni
  have nr : (0:ℝ)<n := lt_of_lt_of_le (Real.exp_pos _) ne
  have nsr : (n:ℝ) ≤ s := by exact_mod_cast ns
  have ln : 0<Real.log (n:ℝ) := by linarith
  have ls : 0<Real.log (s:ℝ) := ln.trans_le (Real.log_le_log nr nsr)
  have ll : 0<Real.log (Real.log (n:ℝ)) := Real.log_pos lg
  have sr : (0:ℝ)<s := nr.trans_le nsr
  have dn : 0<D n := by dsimp [D];positivity
  have de : D n = (Real.sqrt n/Real.log n)*w n := by
    dsimp [D,w]
    rw [show (n:ℝ)*Real.log (Real.log n)/Real.log n^3 =
        ((n:ℝ)/(Real.log n)^2)*(Real.log (Real.log n)/Real.log n) by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity),Real.sqrt_sq ln.le]
  have ant := Real.log_div_sqrt_antitoneOn ne (ne.trans nsr) nsr
  have mono : Real.sqrt n/Real.log n ≤ Real.sqrt s/Real.log s := by
    apply (div_le_div_iff₀ ln ls).mpr
    have u := (div_le_div_iff₀ (Real.sqrt_pos.mpr sr) (Real.sqrt_pos.mpr nr)).mp ant
    linarith
  have lhs : Real.sqrt n/Real.log n ≤ C*(a n:ℝ) := by
    refine mono.trans ((div_le_iff₀ ls).mpr ?_)
    rw [en];linarith
  have up' := (div_lt_iff₀ dn).mp up
  rw [de] at up'
  have small := (lt_div_iff₀ (by positivity : 0<2*C)).mp wt
  have pos : 0 < Real.sqrt n/Real.log n := by positivity
  nlinarith only [lhs,mul_lt_mul_of_pos_left up' hC,mul_lt_mul_of_pos_left small pos]

end A192393Transfer


namespace A192393Transfer
open OMA.S_oeis_a192393 Filter Real
open scoped Topology

noncomputable def short (t h : ℕ) : ℕ := ((Finset.Ioc (t-h) t).filter Nat.Prime).card

/-- A statement about ordinary integer window endpoints and the number of
primes in a dyadic interval. No semiprime or A192393 predicate occurs here.
Zaccagnini's mean-square theorem and the prime number theorem give this
strict inequality for all sufficiently large m. -/
noncomputable def exceptionBound (m : ℕ) : Prop := by
  classical
  exact ((Finset.Ico (4*m^2) (8*m^2)).filter (fun t : ℕ =>
      2*Real.log t*(short t m : ℝ) < (m:ℝ))).card <
    ((Finset.Ico (2*m^2) (4*m^2)).filter Nat.Prime).card

theorem of_exception_bound (input : ∀ᶠ m : ℕ in atTop, exceptionBound m) :
    ¬ (type_of% @OMA.S_oeis_a192393.main) := by
  classical
  apply refute_of_rich_windows 6 (by norm_num)
  intro B
  obtain ⟨M,hM⟩ := eventually_atTop.mp input
  let m := max M B + 1
  have hm : 1 ≤ m := by dsimp [m];omega
  have bm : B ≤ m := by dsimp [m];omega
  have eb := hM m (by dsimp [m];omega)
  let P := (Finset.Ico (2*m^2) (4*m^2)).filter Nat.Prime
  let E := (Finset.Ico (4*m^2) (8*m^2)).filter (fun t : ℕ => 2*Real.log t*(short t m : ℝ) < (m:ℝ))
  change E.card < P.card at eb
  have witness : ∃ p ∈ P, 2*p ∉ E := by
    by_contra! none
    have le : P.card ≤ E.card := Finset.card_le_card_of_injOn (fun p : ℕ => 2*p)
      (fun p hp => none p hp) (fun p _ q _ h => by change 2*p=2*q at h;omega)
    omega
  obtain ⟨p,hp,ep⟩ := witness
  obtain ⟨range,prime⟩ := Finset.mem_filter.mp hp
  obtain ⟨pl,pu⟩ := Finset.mem_Ico.mp range
  let s := 2*p
  have sl : 4*m^2 ≤ s := by dsimp [s];omega
  have su : s < 8*m^2 := by dsimp [s];omega
  have good : (m:ℝ) ≤ 2*Real.log s*(short s m : ℝ) := by
    by_contra! h
    exact ep (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨sl,su⟩,h⟩)
  have sq : (m:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast (show m^2 ≤ s by omega)
  have sq' : (s:ℝ) ≤ (3*(m:ℝ))^2 := by
    have h : (s:ℝ) < 8*(m:ℝ)^2 := by exact_mod_cast su
    nlinarith [sq_nonneg (m:ℝ)]
  have mr : (m:ℝ) ≤ Real.sqrt s := (Real.le_sqrt (by positivity) (by positivity)).mpr sq
  have sr : Real.sqrt s ≤ 3*(m:ℝ) := (Real.sqrt_le_left (by positivity)).mpr sq'
  have cop : ¬s.Prime := Nat.not_prime_mul (by decide : 2≠1) prime.ne_one
  have ms : m ≤ s := by nlinarith only [sl,hm,Nat.le_self_pow (by decide : 2≠0) m]
  have small : short s m ≤ window s := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨bounds,pq⟩ := Finset.mem_filter.mp hq
    obtain ⟨ql,qu⟩ := Finset.mem_Ioc.mp bounds
    have lt : q < s := lt_of_le_of_ne qu (fun e => cop (e ▸ pq))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,pq,?_⟩
    have gap : s ≤ q+m := by omega
    have realGap : (s:ℝ) ≤ (q:ℝ)+m := by exact_mod_cast gap
    linarith
  have lg : 0 ≤ Real.log (s:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
  refine ⟨s,bm.trans ms,⟨2,p,Nat.prime_two,prime,rfl⟩,?_⟩
  have cmp := mul_le_mul_of_nonneg_left (show (short s m:ℝ) ≤ window s by exact_mod_cast small) lg
  linarith

end A192393Transfer
