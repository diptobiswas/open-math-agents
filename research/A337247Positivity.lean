import OMAStatements.S_oeis_a337247

namespace A337247Pos
open OMA.S_oeis_a337247

private def F (n j : ℕ) : ℚ :=
  if j≤n then (-1:ℚ)^j*20^(n-j)*(n+2*j).factorial /
      ((n-j).factorial*(j.factorial : ℚ)^3) else 0

private theorem fnz (n : ℕ) : (n.factorial : ℚ)≠0 := by exact_mod_cast n.factorial_ne_zero

private theorem stepN (n j : ℕ) :
    F n j = ((n:ℚ)+1-j)/(20*(n+1+2*j))*F (n+1) j := by
  by_cases h : j≤n
  · have h' : j≤n+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+1-j=(n-j)+1 by omega,
      show n+1+2*j=(n+2*j)+1 by omega,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hj : ((n-j : ℕ):ℚ)=(n:ℚ)-j := Nat.cast_sub h
    have hn : (n:ℚ)+1+2*j ≠ 0 := by positivity
    have hn' : (((n-j:ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hn,hn']
    push_cast
    rw [hj]
    ring
  · by_cases h' : j=n+1
    · subst j
      simp [F]
    · simp [F,h,show ¬j≤n+1 by omega]

private theorem stepJ (n j : ℕ) :
    F n (j+1) =
      -(((n:ℚ)-j)*(n+2*j+1)*(n+2*j+2))/(20*(j+1)^3)*F n j := by
  by_cases h : j+1≤n
  · have h' : j≤n := by omega
    have e : n-j=(n-(j+1))+1 := by omega
    simp only [F,if_pos h,if_pos h',show n+2*(j+1)=(n+2*j)+1+1 by omega,
      e,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hq : ((n-(j+1):ℕ):ℚ)=(n:ℚ)-(j+1) := by exact_mod_cast (Nat.cast_sub (R := ℚ) h)
    have hd : (((n-(j+1):ℕ):ℚ)+1)≠0 := by positivity
    field_simp [fnz,hd]
    push_cast
    rw [hq]
    ring
  · by_cases eq : j=n
    · subst j; simp [F]
    · simp [F,h,show ¬j≤n by omega]

private def c0 (n : ℚ) := -3*(n+1)*(n+2)^2
private def c1 (n : ℚ) := (n+1)*(99*n^2+257*n+200)
private def c2 (n : ℚ) := -40*(2*n+1)*(45*n^2+96*n+67)
private def c3 (n : ℚ) := 8000*(3*n^3+7*n-2)
private def c4 (n : ℚ) := 320000*(n-1)^2

private def G (m j : ℕ) : ℚ :=
  let n : ℚ := m+2
  let x : ℚ := j
  let a := 6*(27*n^3+99*n^2+141*n+61)
  let b := 3*(27*n^4+99*n^3+69*n^2-83*n-64)
  let d : ℚ := m+4+2*x
  x^3*(a*x+b)/(d*(d-1)*(d-2)*(d-3))*F (m+4) j

set_option maxHeartbeats 2000000 in
private theorem telescope (m j : ℕ) :
    c0 (m+2)*F (m+4) j+c1 (m+2)*F (m+3) j+c2 (m+2)*F (m+2) j+
    c3 (m+2)*F (m+1) j+c4 (m+2)*F m j = G m (j+1)-G m j := by
  unfold G
  dsimp only
  rw [stepJ (m+4) j, stepN m j,stepN (m+1) j,stepN (m+2) j,stepN (m+3) j]
  push_cast
  have d1 : 0 < (m:ℚ)+4+2*j-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d2 : 0 < (m:ℚ)+4+2*j-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have d3 : 0 < (m:ℚ)+4+2*j-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e1 : 0 < (m:ℚ)+4+2*(j+1)-1 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e2 : 0 < (m:ℚ)+4+2*(j+1)-2 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  have e3 : 0 < (m:ℚ)+4+2*(j+1)-3 := by linarith only [Nat.cast_nonneg (α := ℚ) m, Nat.cast_nonneg (α := ℚ) j]
  unfold c0 c1 c2 c3 c4
  field_simp [d1.ne',d2.ne',d3.ne',e1.ne',e2.ne',e3.ne']
  ring

private def B (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n+1), F n j

private theorem choose_q (n k : ℕ) (h : k≤n) :
    (n.choose k : ℚ) = n.factorial/(k.factorial*(n-k).factorial : ℚ) := by
  apply (eq_div_iff (mul_ne_zero (fnz _) (fnz _))).mpr
  have e := Nat.choose_mul_factorial_mul_factorial h
  exact_mod_cast (by simpa only [mul_assoc] using e :
    n.choose k*(k.factorial*(n-k).factorial) = n.factorial)

private theorem B_inner (n : ℕ) :
    B n=(-1:ℚ)^n*OMA.S_oeis_a337247.inner n := by
  unfold B OMA.S_oeis_a337247.inner
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤n := by have := Finset.mem_range.mp hj; omega
  have sign : (-1:ℚ)^n*(-20:ℚ)^(n-j) = (-1:ℚ)^j*20^(n-j) := by
    calc
      _ = (-1:ℚ)^j*((-1:ℚ)^(n-j)*(-1:ℚ)^(n-j))*20^(n-j) := by
        conv_lhs => lhs; rw [show n=j+(n-j) by omega,pow_add]
        rw [show (-20:ℚ)=(-1)*20 by norm_num,mul_pow]
        ring
      _ = _ := by rw [←mul_pow]; norm_num
  simp only [F,if_pos h,choose_q n j h,
    choose_q (n+2*j) (2*j) (by omega),choose_q (2*j) j (by omega),
    show n+2*j-2*j=n by omega,show 2*j-j=j by omega]
  field_simp [fnz]
  linear_combination -sign

private theorem sum_extend (n m : ℕ) (h : n < m) :
    ∑ j ∈ Finset.range m, F n j = B n := by
  unfold B
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hsmall
  have hh : n < j := by simpa using hsmall
  simp [F,hh.not_ge]

private theorem recurrence (m : ℕ) :
    c0 (m+2)*B (m+4)+c1 (m+2)*B (m+3)+c2 (m+2)*B (m+2)+
    c3 (m+2)*B (m+1)+c4 (m+2)*B m = 0 := by
  have htel (l : ℕ) : ∑ j ∈ Finset.range l, (G m (j+1)-G m j) = G m l-G m 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ,ih]; ring
  have h := Finset.sum_congr (s₁ := Finset.range (m+5)) rfl (fun j _ => telescope m j)
  rw [htel] at h
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [sum_extend _ _ (by omega),sum_extend _ _ (by omega),sum_extend _ _ (by omega),
    sum_extend _ _ (by omega),sum_extend _ _ (by omega)] at h
  simpa [G,F] using h

private def w0 (m : ℚ) : ℚ := 5841360+m*(8654628+m*(5257256+m*(1673875+m*(294065+m*(26937+m*(999))))))
private def w1 (m : ℚ) : ℚ := 538734400+m*(937682160+m*(674611560+m*(256793320+m*(54536040+m*(6126120+m*(284400))))))
private def w2 (m : ℚ) : ℚ := 2329344000+m*(4416640000+m*(3485072000+m*(1479016000+m*(354408000+m*(45144000+m*(2376000))))))
private def w3 (m : ℚ) : ℚ := 2383360000+m*(6451840000+m*(6152640000+m*(2514880000+m*(462400000+m*(31680000)))))
private def wd (m : ℚ) : ℚ := 43200+m*(64080+m*(39348+m*(12807+m*(2331+m*(225+m*(9))))))
private theorem recur2 (m : ℕ) :
    wd m*B (m+5) = -(w0 m)*B (m+3) - w1 m*B (m+2) + w2 m*B (m+1) + w3 m*B m := by
  have h := recurrence m
  have k := recurrence (m+1)
  push_cast at k
  unfold wd w0 w1 w2 w3 c0 c1 c2 c3 c4 at *
  linear_combination (norm := (unfold c1 c0; ring)) -(c1 ((m:ℚ)+3))*h + c0 ((m:ℚ)+2)*k

private theorem margin (m : ℕ) :
    w0 m*36^3+w1 m*36^2+w2 m*36+w3 m ≤ wd m*36^5 := by
  have e : wd m*36^5-(w0 m*36^3+w1 m*36^2+w2 m*36+w3 m) =
    1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by unfold wd w0 w1 w2 w3; ring
  have h : 0 ≤ 1555164784640+(m:ℚ)*(2090195274752+(m:ℚ)*(1128028743552+(m:ℚ)*(307730405312+(m:ℚ)*(43326963776+(m:ℚ)*(2751801408+(m:ℚ)*(43467840)))))) := by positivity
  linarith only [e,h]

private theorem advance (m : ℕ)
    (h0 : |B m|≤(36:ℚ)^m/150)
    (h1 : |B (m+1)|≤(36:ℚ)^(m+1)/150)
    (h2 : |B (m+2)|≤(36:ℚ)^(m+2)/150)
    (h3 : |B (m+3)|≤(36:ℚ)^(m+3)/150) :
    |B (m+5)|≤(36:ℚ)^(m+5)/150 := by
  have p0 : 0 ≤ w0 m := by unfold w0; positivity
  have p1 : 0 ≤ w1 m := by unfold w1; positivity
  have p2 : 0 ≤ w2 m := by unfold w2; positivity
  have p3 : 0 ≤ w3 m := by unfold w3; positivity
  have pd : 0 < wd m := by unfold wd; positivity
  apply (le_of_mul_le_mul_left _ pd)
  calc
    wd m*|B (m+5)| = |wd m*B (m+5)| := by rw [abs_mul,abs_of_pos pd]
    _ ≤ w0 m*|B (m+3)|+w1 m*|B (m+2)|+w2 m*|B (m+1)|+w3 m*|B m| := by
      rw [recur2]
      have e1 := abs_add_le (-(w0 m)*B (m+3)) (-(w1 m*B (m+2)))
      rw [←sub_eq_add_neg] at e1
      have e2 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)) (w2 m*B (m+1))
      have e3 := abs_add_le (-(w0 m)*B (m+3)-w1 m*B (m+2)+w2 m*B (m+1)) (w3 m*B m)
      simp only [abs_mul,abs_neg,abs_of_nonneg p0,abs_of_nonneg p1,abs_of_nonneg p2,abs_of_nonneg p3] at e1 e2 e3
      linarith only [e1,e2,e3]
    _ ≤ w0 m*(36^(m+3)/150)+w1 m*(36^(m+2)/150)+w2 m*(36^(m+1)/150)+w3 m*(36^m/150) := by
      gcongr
    _ ≤ wd m*(36^(m+5)/150) := by
      have h := mul_le_mul_of_nonneg_right (margin m) (by positivity : 0 ≤ (36:ℚ)^m/150)
      simp only [pow_add]
      linarith only [h]

private def reference (n : ℕ) : ℚ := ([1, 14, 10, -5080, -93350, 1372244, 92251216, 965592320, -49023422630, -1842695018500, -1822265468660, 1475115186367760, 35258671153510000, -440934029682378400, -40544896939651352000, -561585962758625351680, 22418962899951677136730, 1023615619974211422821900] : List ℚ).getD n 0

private theorem reference_eq (n : ℕ) (hn : n≤17) : B n=reference n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> norm_num [B,F,reference,Finset.sum_range_succ,Nat.factorial]
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      have r := recurrence m
      rw [ih (m+3) (by omega) (by omega),ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega),ih m (by omega) (by omega)] at r
      have checked : c0 (m+2)*reference (m+4)+c1 (m+2)*reference (m+3)+
          c2 (m+2)*reference (m+2)+c3 (m+2)*reference (m+1)+c4 (m+2)*reference m = 0 := by
        have hm : m≤13 := by omega
        interval_cases m <;> norm_num [reference,c0,c1,c2,c3,c4]
      have nz : c0 (m+2)≠0 := by unfold c0; positivity
      apply (mul_left_cancel₀ nz)
      linarith only [r,checked]

private theorem bound (k : ℕ) : |B (k+13)| ≤ (36:ℚ)^(k+13)/150 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<5
    · rw [reference_eq _ (by omega)]
      interval_cases k <;> norm_num [reference]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
      exact advance (j+13) (ih j (by omega)) (ih (j+1) (by omega))
        (ih (j+2) (by omega)) (ih (j+3) (by omega))

private def point (n : ℕ) : ℚ :=
  (4*n+1)*((2*n).choose n : ℚ)*B n/160^n

private def runningSum (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, point k

private theorem original (n : ℕ) :
    a n=160^(n-1)*runningSum n/(n*((2*n).choose n : ℚ)) := by
  unfold a runningSum
  push_cast
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have lt := Finset.mem_range.mp hk
  have pw : (160:ℚ)^(n-1)=160^(n-1-k)*160^k := by rw [←pow_add,show n-1-k+k=n-1 by omega]
  unfold point
  rw [B_inner,pw]
  field_simp

private def tail (n : ℕ) : ℚ := (40*n+370)*(9/10)^n/150

private theorem lower_point (n : ℕ) (hn : 13≤n) :
    -((4*(n:ℚ)+1)*(9/10)^n/150) ≤ point n := by
  have bn : |B n| ≤ (36:ℚ)^n/150 := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    exact bound k
  have bin : ((2*n).choose n:ℚ) ≤ (4:ℚ)^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have h : |point n| ≤ (4*(n:ℚ)+1)*(9/10)^n/150 := by
    unfold point
    rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℚ)≤(4*n+1)*((2*n).choose n:ℚ) by positivity),
      abs_of_pos (show (0:ℚ)<160^n by positivity)]
    calc
      _ ≤ (4*(n:ℚ)+1)*4^n*(36^n/150)/160^n := by gcongr
      _ = _ := by
        rw [div_pow,show (9:ℚ)^n= (4^n*36^n)/(16:ℚ)^n by rw [←mul_pow,←div_pow]; norm_num]
        field_simp
        rw [show (160:ℚ)^n=16^n*10^n by rw [←mul_pow]; norm_num]
  exact (abs_le.mp h).1

private theorem small_partial (n : ℕ) (hn : 0<n) (hi : n≤13) :
    (n=13 → tail 13 < runningSum n) ∧ 0 < runningSum n := by
  have vals : runningSum n = ∑ k ∈ Finset.range n,
      (4*(k:ℚ)+1)*((2*k).choose k:ℚ)*reference k/160^k := by
    unfold runningSum point
    apply Finset.sum_congr rfl
    intro k hk
    rw [reference_eq _ (by have := Finset.mem_range.mp hk; omega)]
  rw [vals]
  interval_cases n <;> norm_num [tail,reference,Finset.sum_range_succ,Nat.choose]

private theorem positive_partial (n : ℕ) (hn : 0<n) : 0<runningSum n := by
  by_cases small : n≤13
  · exact (small_partial n hn small).2
  have margin_all (k : ℕ) : tail (k+13)<runningSum (k+13) := by
    induction k with
    | zero => exact (small_partial 13 (by decide) (by decide)).1 rfl
    | succ k ih =>
      let j := k+13
      have lo := lower_point j (by dsimp [j]; omega)
      have prev : tail j < runningSum j := ih
      change tail (j+1)<runningSum (j+1)
      have succ : runningSum (j+1)=runningSum j+point j := Finset.sum_range_succ _ _
      rw [succ]
      have eqn : tail (j+1) = tail j - (4*(j:ℚ)+1)*(9/10)^j/150 := by
        unfold tail
        push_cast
        rw [pow_succ]
        ring
      linarith only [eqn,lo,prev]
  obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
  have t : 0≤tail (k+13) := by unfold tail; positivity
  exact lt_of_le_of_lt t (margin_all k)

theorem positivity (n : ℕ) (hn : 1<n) : 0<a n := by
  rw [original]
  have ps := positive_partial n (by omega)
  have hc : (0:ℚ)<((2*n).choose n:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n≤2*n)
  have hq : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  positivity

end A337247Pos
