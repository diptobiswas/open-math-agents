import OMAStatements.S_oeis_a128276

namespace PrimeGenerating
open OMA.S_oeis_a128276

/-- At every prime there is one input that simultaneously avoids all factor-pair forms. -/
theorem local_input {N : ℕ} (evenN : 2 ∣ N) (sf : Squarefree N)
    {p : ℕ} (hp : p.Prime) :
    ∃ x : ℕ, ¬p ∣ x ∧ ∀ d e : ℕ, d*e=N → ¬p ∣ d*x+e := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases divides : p ∣ N
  · refine ⟨1, hp.not_dvd_one, ?_⟩
    intro d e h bad
    rw [mul_one] at bad
    have hc := Nat.coprime_of_squarefree_mul (h ▸ sf)
    have both : p ∣ d ∧ p ∣ e := by
      rcases hp.dvd_mul.mp (h ▸ divides) with hd | he
      · exact ⟨hd,(Nat.dvd_add_iff_right hd).mpr bad⟩
      · exact ⟨(Nat.dvd_add_iff_left he).mpr bad,he⟩
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd both.1 both.2)
  · have char_ne : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      rintro rfl
      exact divides evenN
    obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare char_ne
    have hn : (N : ZMod p) ≠ 0 := fun h => divides ((ZMod.natCast_eq_zero_iff _ _).mp h)
    let x : ZMod p := -z / N
    have eqx : (N : ZMod p)*x = -z := by dsimp [x]; field_simp
    refine ⟨x.val, ?_, ?_⟩
    · intro h
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ZMod.natCast_zmod_val] at hh
      apply hz
      have zz : z = 0 := by rw [hh,mul_zero] at eqx; exact neg_eq_zero.mp eqx.symm
      rw [zz]; exact IsSquare.zero
    · intro d e h bad
      have he : (d : ZMod p)*e=N := by rw [← Nat.cast_mul,h]
      have hb := (ZMod.natCast_eq_zero_iff _ _).mpr bad
      push_cast at hb
      rw [ZMod.natCast_zmod_val] at hb
      refine hz ⟨(e : ZMod p), ?_⟩
      linear_combination eqx + x * he - (e : ZMod p)*hb

/-- Dickson applies with any finite indexing type. -/
private theorem tuple {ι : Type} [Fintype ι] (hyp : PrimeKTuple)
    (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (loc : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i, ¬p ∣ a i*x+b i) :
    Set.Infinite {x : ℕ | ∀ i, (a i*x+b i).Prime} := by
  classical
  let E := Fintype.equivFin ι
  have hh := hyp _ (fun j => a (E.symm j)) (fun j => b (E.symm j))
    (fun j => ha _) (by
      intro p hp
      obtain ⟨x,hx⟩ := loc p hp
      refine ⟨x,?_⟩
      intro h
      obtain ⟨j,_,hj⟩ := (Nat.prime_iff.mp hp |>.dvd_finsetProd_iff _).mp h
      exact hx _ hj)
  exact hh.mono (fun x h i => by simpa using h (E i))

/-- Every even squarefree base has arbitrarily large prime extensions under Dickson. -/
theorem extensions (hyp : PrimeKTuple) {N : ℕ} (hn : 0 < N) (evenN : 2 ∣ N)
    (sf : Squarefree N) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ ∀ d e : ℕ, d*e = N*q → (d+e).Prime := by
  classical
  let D := {d // d ∈ N.divisors}
  let a : Option D → ℕ := fun i => i.elim 1 (fun d => d.val)
  let b : Option D → ℕ := fun i => i.elim 0 (fun d => N/d.val)
  have h := tuple hyp a b (by
    intro i
    cases i with
    | none => exact Nat.zero_lt_one
    | some d => exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.prop).1 hn)
    (by
      intro p hp
      obtain ⟨x,hx,hl⟩ := local_input evenN sf hp
      refine ⟨x,?_⟩
      intro i
      cases i with
      | none => simpa [a,b] using hx
      | some d => exact hl _ _ (Nat.mul_div_cancel' (Nat.mem_divisors.mp d.prop).1))
  obtain ⟨q,hq,hgt⟩ := h.exists_gt bound
  have qp : q.Prime := by simpa [a,b] using hq none
  refine ⟨q,hgt,qp,?_⟩
  have form : ∀ t u : ℕ, t*u=N → (t*q+u).Prime := by
    intro t u htu
    have htd : t ∣ N := ⟨u,htu.symm⟩
    have hpart := hq (some ⟨t,Nat.mem_divisors.mpr ⟨htd,hn.ne'⟩⟩)
    change (t*q+N/t).Prime at hpart
    rwa [← htu,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos htd hn)] at hpart
  intro d e heq
  have hdq : q ∣ d*e := heq ▸ Nat.dvd_mul_left _ _
  rcases qp.dvd_mul.mp hdq with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have hh : (t*e)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t] using form t e (Nat.mul_right_cancel qp.pos hh)
  · have hh : (t*d)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t,add_comm d] using form t d (Nat.mul_right_cancel qp.pos hh)

theorem conditional (hyp : PrimeKTuple) :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, OddPrimeProduct n m ∧ Good m := by
  have all : ∀ n : ℕ, ∃ m : ℕ, Odd m ∧ m.primeFactorsList.length = n ∧
      Squarefree (2*m) ∧ Good m := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by decide, by simp, by simpa using Nat.squarefree_two, ?_⟩
      intro d hd
      have hh := Nat.prime_two.eq_one_or_self_of_dvd d (by simpa using hd)
      rcases hh with rfl | rfl <;> decide
    | succ n ih =>
      obtain ⟨m,oddm,len,sf,_⟩ := ih
      have hm : 0 < m := by obtain ⟨j,hj⟩ := oddm; omega
      obtain ⟨q,hq,qp,forms⟩ := extensions hyp (by omega : 0 < 2*m) (dvd_mul_right 2 m) sf (2*m)
      have cop := (qp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hq) (Nat.le_of_dvd (by omega) h))).symm
      refine ⟨m*q,oddm.mul (qp.odd_of_ne_two (by omega)), ?_, ?_, ?_⟩
      · rw [(Nat.perm_primeFactorsList_mul hm.ne' qp.ne_zero).length_eq,
          List.length_append,Nat.primeFactorsList_prime qp,len]
        rfl
      · rw [← mul_assoc, Nat.squarefree_mul cop]
        exact ⟨sf,(Nat.prime_iff.mp qp).squarefree⟩
      · intro d hd
        apply forms
        rw [mul_assoc]
        exact Nat.mul_div_cancel' hd
  intro n _
  obtain ⟨m,h1,h2,_,h3⟩ := all n
  exact ⟨m,⟨h1,h2⟩,h3⟩

end PrimeGenerating

namespace A128276Factorization
open OMA.S_oeis_a128276

theorem squarefree_of_good {m : ℕ} (hm : 0 < m) (h : Good m) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  rintro p hp ⟨k,hk⟩
  have hkpos : 0 < k := by by_contra! h0; simp [show k=0 by omega] at hk; omega
  have eq : p*(2*p*k)=2*m := by rw [hk]; ring
  have dvd : p ∣ 2*m := ⟨_,eq.symm⟩
  have pp := h p dvd
  rw [← Nat.eq_div_of_mul_eq_right hp.ne_zero eq] at pp
  have pd : p ∣ p+(2*p*k) := dvd_add (dvd_refl p) (by use 2*k; ring)
  rcases pp.eq_one_or_self_of_dvd p pd with bad | bad
  · exact hp.ne_one bad
  · have hp0 := hp.pos
    have hpos : 0 < 2*p*k := by positivity
    omega

/-- The three smallest odd prime factors are 3, 5 and 7. -/
def H1 : Prop := ∀ r q : ℕ, r.Prime → q.Prime → 7 < r → r < q →
  105*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=210*r*q ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

/-- All other strictly increasing five-tuples of odd primes. -/
def H2 : Prop := ∀ a b c r q : ℕ, a.Prime → b.Prime → c.Prime → r.Prime → q.Prime →
  3 ≤ a → a < b → b < c → c < r → r < q → (a ≠ 3 ∨ b ≠ 5 ∨ c ≠ 7) →
  a*b*c*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128276.main := by
  intro first rest
  refine ⟨?_,PrimeGenerating.conditional⟩
  intro m bound oddprod good
  obtain ⟨oddm,hl⟩ := oddprod
  have hm : 0 < m := by obtain ⟨z,hz⟩ := oddm; omega
  have sf := squarefree_of_good hm good
  have distinct := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp sf
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  have product := Nat.prod_primeFactorsList hm.ne'
  have plist : ∀ u ∈ m.primeFactorsList, Nat.Prime u := fun u h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a,l₁,ha,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨b,l₂,hb,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c,l₃,hc,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨r,l₄,hr,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨q,l₅,hq,hl⟩ := List.length_eq_succ_iff.mp hl
  have hnil := List.length_eq_zero_iff.mp hl
  rw [← ha,← hb,← hc,← hr,← hq,hnil] at distinct sorted product plist
  simp [List.pairwise_cons] at distinct sorted
  have pa := plist a (by simp)
  have pb := plist b (by simp)
  have pc := plist c (by simp)
  have pr := plist r (by simp)
  have pq := plist q (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one] at product
  have eqm : a*b*c*r*q=m := by simpa only [mul_assoc] using product
  have na : a ≠ 2 := by
    rintro rfl
    obtain ⟨z,hz⟩ := oddm
    omega
  have age : 3 ≤ a := by have := pa.two_le; omega
  have ord : a<b ∧ b<c ∧ c<r ∧ r<q := by grind
  have obs : ∃ d e t : ℕ, d*e=2*m ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
    by_cases special : a=3 ∧ b=5 ∧ c=7
    · obtain ⟨rfl,rfl,rfl⟩ := special
      have eqm' : 105*r*q=m := eqm
      rw [← eqm'] at bound ⊢
      convert first r q pr pq ord.2.2.1 ord.2.2.2 bound using 1
      ring_nf
    · rw [← eqm] at bound ⊢
      exact rest a b c r q pa pb pc pr pq age ord.1 ord.2.1 ord.2.2.1 ord.2.2.2
        (by tauto) bound
  obtain ⟨d,e,t,hde,ht,_,hlt,hdiv⟩ := obs
  have hd : d ≠ 0 := by rintro rfl; simp at hde; omega
  have pp := good d ⟨e,hde.symm⟩
  rw [← Nat.eq_div_of_mul_eq_right hd hde] at pp
  rcases pp.eq_one_or_self_of_dvd t hdiv with ht'|ht' <;> omega

end A128276Factorization

/-!
A modular sieve with one bit for each possible product of the two largest primes.
Byte-packed inverses propose residue classes. Each class is explicitly tested
against its linear form before the sieve removes it.
-/
namespace ThreePrimeSieve

private abbrev Pair := ℕ × ℕ
private abbrev Table := ℕ × ℕ

private def strike (p : ℕ) (inverse : ℕ) (de : Pair) : ℕ :=
  let j := (p - (de.2 * ((inverse >>> (8*(de.1%p))) % 256)) % p) % p
  if (de.1*j+de.2) % p = 0 then 2^j else 0

private def bad (cut p : ℕ) (inverse : ℕ) (ds : List Pair) : ℕ :=
  ds.foldr (fun de acc => strike p inverse de ||| acc) (if p ≤ cut then 1 else 0)

private theorem strike_false {p q : ℕ} (tab : ℕ) {de : Pair}
    (no : ¬p ∣ de.1*q+de.2) : (strike p tab de).testBit (q%p) = false := by
  unfold strike
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_two_pow]
    apply decide_eq_false
    intro he
    rw [he] at h
    have eq := ((Nat.mod_modEq q p).mul_left de.1).add (Nat.ModEq.refl de.2)
    exact no (Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm eq) h))
  · simp

private theorem bad_false {cut p q : ℕ} (tab : ℕ)
    (nonzero : p ≤ cut → ¬p ∣ q) (ds : List Pair)
    (no : ∀ de ∈ ds, ¬p ∣ de.1*q+de.2) :
    (bad cut p tab ds).testBit (q%p) = false := by
  induction ds with
  | nil =>
    by_cases small : p ≤ cut
    · have nz : q%p ≠ 0 := fun h => nonzero small (Nat.dvd_of_mod_eq_zero h)
      change (if p ≤ cut then 1 else 0 : ℕ).testBit (q%p) = false
      rw [if_pos small]
      change (2^0 : ℕ).testBit (q%p) = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm nz)
    · simp [bad,small]
  | cons x xs ih =>
    change ((strike p tab x) ||| bad cut p tab xs).testBit _ = false
    rw [Nat.testBit_or,strike_false tab (no _ (by simp)),ih (by simp_all)]
    rfl

/-- Replicate one period by a single integer division and multiplication. -/
private def tiled (bits w n : ℕ) : ℕ :=
  ((2^(w*n)-1)/(2^w-1)) * (bits % 2^w)

private def geom (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^w*geom w n+1

private theorem geom_spec (w n : ℕ) :
    (2^w-1)*geom w n+1=2^(w*n) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,show w*(n+1)=w*n+w by ring,pow_add]
    have h : 1 ≤ (2:ℕ)^w := Nat.one_le_pow _ _ (by decide)
    calc
      _ = (2^w)*((2^w-1)*geom w n)+((2^w-1)+1) := by ring
      _ = (2^w)*((2^w-1)*geom w n+1) := by rw [Nat.sub_add_cancel h]; ring
      _ = _ := by rw [ih]; ring

private theorem tiled_keeps {bits w q n : ℕ} (hw : 0<w) (bound : q<w*n)
    (on : bits.testBit (q%w) = true) : (tiled bits w n).testBit q = true := by
  let b := bits % 2^w
  have hb : b < 2^w := Nat.mod_lt _ (by positivity)
  have p : 0 < 2^w-1 := by have := Nat.one_lt_two_pow hw.ne'; omega
  have eq := geom_spec w n
  have det : (2^w-1)*geom w n = 2^(w*n)-1 := by omega
  change (((2^(w*n)-1)/(2^w-1))*b).testBit q = true
  rw [← det,Nat.mul_div_cancel_left _ p]
  have bOn : b.testBit (q%w) = true := by
    simp [b,Nat.testBit_mod_two_pow,Nat.mod_lt q hw,on]
  clear on eq det
  induction n generalizing q with
  | zero => simp at bound
  | succ n ih =>
    rw [geom,add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb]
    split <;> rename_i h
    · simpa [Nat.mod_eq_of_lt h] using bOn
    · apply ih
      · rw [Nat.mul_succ] at bound; omega
      · rwa [← Nat.mod_eq_sub_mod (by omega : w ≤ q)]

private def stage (cut off : ℕ) (ds : List Pair) (hi : ℕ) (row : Table) (acc : ℕ) : ℕ :=
  let p := row.1
  let k := (hi+off%p)/p+1
  if 2 ≤ p ∧ p ≤ 229 ∧ hi+off%p < p*k then
    let permitted := (2^p-1) ^^^ bad cut p row.2 ds
    acc &&& (tiled permitted p k >>> (off%p))
  else acc

private theorem stage_keeps {cut off i hi acc : ℕ} (ds : List Pair) (row : Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (stage cut off ds hi row acc).testBit i = true := by
  unfold stage
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    refine ⟨alive,tiled_keeps (by omega : 0<row.1) (by omega) ?_⟩
    have hs : (off%row.1+i)%row.1=(off+i)%row.1 := by simp [Nat.add_mod]
    rw [hs]
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
        bad_false row.2 (unit _ h.1) ds (no _ h.1 h.2.1)]
    simp [Nat.mod_lt _ (by omega : 0 < row.1)]
  · exact alive

private def sieve (cut off : ℕ) (ds : List Pair) (hi : ℕ) : List Table → ℕ → ℕ
  | [], acc => acc
  | row::rows, acc =>
    sieve cut off ds hi rows (stage cut off ds hi row acc)

private theorem sieve_keeps {cut off i hi acc : ℕ} (ds : List Pair) (rows : List Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (sieve cut off ds hi rows acc).testBit i = true := by
  induction rows generalizing acc with
  | nil => exact alive
  | cons r rs ih =>
    simp only [sieve]
    exact ih (stage_keeps ds r unit le alive no)

private def pairs : List ℕ → List Pair
  | [] => [(1,1)]
  | f::fs => (pairs fs).flatMap fun (d,e) => [(f*d,e),(d,f*e)]

private theorem pairs_sound (fs : List ℕ) : ∀ de ∈ pairs fs, de.1*de.2=fs.prod := by
  induction fs with
  | nil => simp [pairs]
  | cons f fs ih =>
    intro de h
    obtain ⟨⟨d,e⟩,hd,he⟩ := List.mem_flatMap.mp h
    have eq := ih _ hd
    change d*e = fs.prod at eq
    simp at he
    rcases he with rfl|rfl <;> simp [mul_left_comm,mul_assoc,eq]

private def tables : List Table := [
  (2, 0x100),
  (3, 0x20100),
  (5, 0x402030100),
  (7, 0x6030205040100),
  (11, 0xa05070802090304060100),
  (13, 0xc06040305020b080a09070100),
  (17, 0x10080b040a0e0c020f0503070d06090100),
  (19, 0x1209060e0f03080702110c0b1004050d0a0100),
  (23, 0x160b0f1109130d14051002150712030a040e06080c0100),
  (29, 0x1c0e130717180412101a150c14021b091108030d0b190506160a0f0100),
  (31, 0x1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100),
  (37, 0x24120c0916061517040b0a03111d201e0d02231807050814221b1a210e101f0f1c19130100),
  (41, 0x28141b0a0822230509041a1116261e170c191c02270d101d120b0313180f2520240607211f0e150100),
  (43, 0x2a150e2011070610131e271921031408051f090f02291c220c262317280a12040d181b25241a0b1d160100),
  (47, 0x2e171f231c2714291a0e112b120a192c0b0d2a072620022d0f09280522240316251d041e2115061b08130c10180100),
  (53, 0x341a230d152c0f212f2518160422072b1c32272d050c170b240233112a1e2930080e03190a2e13311f1d10061426092028121b0100),
  (59, 0x3a1d272c2f312a160d3510360915370b34241f380e08291b2122182802391323191a2012332d031c170730042632052b062e25110a0c0f141e0100),
  (61, 0x3c1e140f0c0a1a261b060b050e0d04132b2c10031d2435212707092515023b28183436161c0819203a2d11122a39302f38323722172333312e291f0100),
  (67, 0x42211632280b131934140627242b3a2e3f1a070a3303203508123e371e1d361702412c0d26250c05313b0e234010393c29041509181f1c3d2f0f2a30381b112d220100),
  (71, 0x46232f350e3b0a3e3f073a413c05341f194338271b1d2544111e1526161a10332b300245171c14372d312132293603222a2c200f042e2813420b060d4008093d0c391218240100),
  (73, 0x482418121d0c3409083335061c1a22291e04173e423f1303230e1b0d051128392a0f190247303a1f102138443c2e3b2646360a070b32452b20272f2d4314164140153d2c3731250100),
  (79, 0x4e271a3b3f0d2d4523472b2e063e154a4139364b0f3d18173c03261f31321c2543480944201b024d342f0b46070c2a331d1e30294c13383712400419160e053a11492124082c0a2242101435280100),
  (83, 0x5229373e2145471f2e3a0f4c334d0b392717301d4f31122649432b50142f0846053d40354a18113802511b423b091e13164e0d4b243f0328100a2d41220436233c2c1a48062007441925340c0e32151c2a0100),
  (89, 0x582c3b16474a260b4f5008252913533244540e2848043a3f204138362e5642193e223d2a0c0749140d243c02571d354c4510524d2f1c371b4017032b232118391a1f5511314b0515270646303451090a4e330f12431e2d0100),
  (97, 0x603020183a10530c2b1d2c08525a54063946333f3c163b041f294f2d0a2a19032f4d24234c4a5c501a1e090b1c4e21025f40134556584347110517153e3d14325e483757341238425d264b25222e1b285b0d070f59354436550e51274941310100),
  (101, 0x643243191454483f380a372a1f244a525f1c5505184e4f15044256125e250d2934624b0e1e5d2c35200c36275c5a3a3d44026321282b0b093e2f594530390847571a03313c584007530f23615016174d60104906131b41463b2e5b2d261d11514c22330100),
  (103, 0x6633224d29112c5a50481c3c5f16302d06284124310e5e1e46633d0b47185d4a4e03321440544212054c5b07102f2e0f15230265445258393857600c1b6255251327533564191d0a4f205c2a04214909593643263f613a3751082b4b1f170d3b563e1a45340100),
  (107, 0x6a35475040593d285f2044624a5439142c652d1038225d314d25672a3b52450a5e1637681a4c60083c1c66111364424e185c5648026923150f531d2907585a054f2f630b1f510334550d612619304104461e3a0e49335b3e063f5732172109274b0c432e122b1b24360100),
  (109, 0x6c36241b57121f440c62630943461d222006563153685a3b3d5804230f45071121101c03352b5f4f656026342e2d335414552f2c25026b48413e1859193a403f39470d081e0e42386a515d4c5c66285e4a6915303213051a3c17674d4b50272a640a0b61294e5b165249370100),
  (113, 0x70384b1c2d5e100e194f292f1a080f075d456b602b4d3650090d2e044a40333c5967475b3a6e54300b4e155f051b0c28533d1f3f51174c026f255a203252341e4965566c125c2366411d0337162a0a18353e31276d436468213b244611062c146a62695742482258636113445526390100),
  (127, 0x7e3f2a5f4c15126f0e26174a27096e7770071413064b0b2542532f442337567b32381d43180a0d4960033e654f451b5239217a6973571e223151635b662b027d5419241c2e4e5d61280c16055e462d643a301a417c1f367275673c62474d0429485c3b502c3d5a7434796c6b780f0811765835685971106d6a332055400100),
  (131, 0x824157621a6d38311d0d77780a1c605a4d503e486a7d4a3c6e05610e0930262d7f6874282e1f2f24733543802025271e083771442a7232076c466f1849134f5802812b34703a6b143d177c5111593f124c7b655c5e6303404e105f5464555b0f1b04565d537a75227e15473906193b453336292367790b0c7666524b1669212c420100),
  (137, 0x88445b22527227114c2970391558494d082624590d3883617e4f472c5569356b53045a13251207710a4b561c468666757b3f5e6c1f6884160c6f4179805f327a3b6e5c02872d1b4e0f572a0910481a7d7305216a1d2b4a0e142303436d333e7f18827764762f85361e5420345d423a0b2806517c306563813c4031745019603d78621737672e450100),
  (139, 0x8a452e686f1777346c7d65512081251a313675845678066e321024867358820d505e871b0f8039423d2b2a3c6903443711196d0876123043277f6a2c29414b4c3e28382f02895c53634d3f404a625f210c64485b7915831e727a544788224f61604e49520b7c70042d3b7e09331805677b591d8513350716555a71660a6b3a260e1f5714741c235d460100),
  (149, 0x944a6325777c555d21861b3e7e758b79235b2f434e58881f8f3f0b8571901887095c117804622a6c6d27612c6044135a4c926f6a6850418d738365487f0c1a8e374f142e5f53803c64029331591542366781465e077b89164d3012220854452d2b2603493b82513569346e28296b33911d84398c0e7d0524108a5606760d3d4752663a721c0a2017577a0f743840191e70324b0100),
  (151, 0x964b32711e192b84430f60583a610a42476d8f537330692c061d7b7c1a057021206f4582669378755185071868806a1672034a5a5e898c3e620d574e63388b5c48100983236e11415b330295643c56862974148e874f3b0c5f3449408a35590b0e393d4d9425812d172f7f901246221f0431155228777627927d1b1c7a916b2e672444082a50558d365d3f378854136c7e7926654c0100),
  (157, 0x9c4e34275e1a70627a2f390d0c388831783d21668e6b745571065d1c5c445167133c946d8c5f043386474984963a0a79108728034d7d890e0b2e9522127798828058521e5b4a2a852b465a7e35029b681f435772187353427f4b451d1b05268b7b086f928f1420509a75168d24936307195456176a993e113009618a364c59418140972c4829320f377c60256c15659190646e233b2d833f76694f0100),
  (163, 0xa251367a411b5d3d12724a5f19804c7073093c391f2555810d5e0640762615384f8b9556161e756e9f614864867c34929958932f7b035020143b3a13085c771c05795a97899c652b600b710f7f8c213702a16c82172494329843783e071a0c492a9e872c479b9069688f8353a02874104b0a116f271d3f5b4204352e858d4d0e18546b8e7d2d639d4596224e7e846a679a303357238a4459319166468862296d520100),
  (167, 0xa6536f7d648b8f9225325b994d9b59496c667b199f811da0147a44a11780467856363e330991896039a342948d6287505c0a243d3f2255a4295f96403423353c952ba21b791f7f6d1058769c0d985d30867002a53721774a0f9a0b314f973a28882e8c057c126b7284736711487e035285686a839d4b5720451a1365046e471e169e746971512f61279006632d93078a26088e2c413b5e4e0c5a0e4c758215181c432a38540100),
  (173, 0xac56732b45904a6c60796e48852517363d305b938c370f2453992069a7626a1b987554180e8466a0874604727b5e5c123c804ea33e10168b58aa81311135a264a54c8e91052a860c6d078f42a4337f507e9a19237402ab398a94132f5d2e7a096b1ea640a12783a81c1f6108490b789c7c2c035522979d6f0a5f2d719b514f323ba967260d47299f9559381592434b06448d145a899e76211a527d7077968828653f344d41631d68823a570100),
  (179, 0xb25977868f9533439fa141a43773a77b15a971aa117a46528875359325ad7f978d642eae1d924e5530629a3daf236329544407941b740da39d6c5bb02c997da50ba00832531779574c6869495627918489184531284d487802b13b6b668b826e9b2a2f228c5d6a4a4b675c3a9c6081ab13a80e361a870358471610a63f981fac6f5f8a509004761951835e65219605854f261c34068e207e3e2b616d39a209420a9e380c407c0f72121470801e242d3c5a0100),
  (181, 0xb45a3c2d241e9b711412940fa7a80c93950a1309704a766298ae43549c0623a4aaa51f052c64745f80386525043b4d31304c6e578c7c662a7f4e2e03596c9e528e551bada06a825d77166f322f3a7e8a8f409d1c428d346d3d02b37848812873991875262b377b8683469f3e58334b15089a60276317495cb28767368b4f39295e47698584687ab190507d3556415189b096100b1192af196172071d533f6b45aca2ab2022a90d0ea621a3a1441a979188795b0100),
  (191, 0xbe5f7f8f269f6da76a1334af2c968cb392350a69641a53b75416634b4f469ab951493c7aa0058e94b132970dae8941bb982ab00b12917d8543877b23484d61bc2f8839849b1e4e3d22501c623e471d4a21b81719b6ab5a666757aaa4738002bd3f4c1b15685859651409a6a8079e75a278815da36f9d8271a1243b863790035e72779c44387c3a422eadb40f9527047e3611b2288d0e2b31ba1f4583766e06257970745ca96b086ca55b56b58a2d0c332993108bac55185220993040600100),
  (193, 0xc06040304d20371896872310597c5a0c224b84a493729708368d323ead2d38064c110b8649425e5250aab8391eac4e043f1b8ca78e19071f2cb79d77ae1c31035f264869b3666a4325851221052fab2951285d55545c7a7d0d0f7b5653274102bf809a6e6b46b2b44447656d6c649970981692bca0af3c9c7e575b0e58799b62be90a5134a240a95a2baa8331a35a682bd7315a3880917716f637f783bb6b075bb899414838f348bb92a4f2e1d3d769fb5674568b19e3a2ba98aa1749181610100),
  (197, 0xc462833176a41c7baf3bb3526a0e69a08bba72804bbc89293f357c07a3976c50bfa82d5db539654018888e5e23a758770482707d1a3e9a6626b40aae9b36192864c29354b1795691aabd157f6e95c0206b0cb2449247782fa674b8b6242c8d9e8402c341273899a10f0d511f964d7e338113b95aa505305746b0081b346f4c14713203619dac8f2a17bb119f5f2b87ab485543c14e6d1ea267373dad85608c1068981d0675592e22be4990869c3c097a45530b3a255cb75b73128a164aa9214f9442630100),
  (199, 0xc66342959f218eae16b3127499473557750bb2bdb409ad3abfb08c87307e4d8f069e6c692b5933c2a55a256854ba7f1d86c327580f467ba7c018ac3f898a3cab9603624f7c360e98a97982901f7d446171b6bb2d67761034262aa45d5ca39b72504302c58477552c246b6a239da193b751609a0c115666834aa837454e1e2fb9914b7865c4311c8b3d3e881baf07204c81b86fa00441aa480d735fa26d2205946e9c5e5b29c1387a4997403b17088d1abe130a15bc527092802e53b514b11939a6283285640100),
  (211, 0xd269469e2a231e4fa415737b920f0e913e526f740aa337a787497d71500722b2b31f062939a1773a24059dbb4b85cabd9bad5b8ecfa817a22528766d53119059c6c394799f03687e1a862dba89a5081d70123d6c8bb861c7408f33ac9865bfc857b782c05e977f4702d18c543c7513511c7c0b146e3b27a044930c721b486796c163b6cb2e4a19a64db9556bd0345a3f100d7a43c280665dabae31bc2b044578263816094e881836ceaf995c329aaacdb42021b1cc8362568a4c2c9c30c95f64819542c5c4415860be2f84b5b0a9358d6a0100),
  (223, 0xde6f4aa75925bfc3639c518278cf68d176a1b04e8a987e416b3c21d77b34bbd81b3bacc00658282757458c4c6d3fcc905ba5bc1e7a8096db85ad221a6acd2e6c187dd58d2a56c960a8036e2c8b14af830b9bb492ca46292605a6318fd366a948c89d09c2aa5ed20fce3d19402d4b02dd94b29fc6a211d00d81351dd642179736790c50ae39dab9b699154d2b44d45c30cb54b371dc377f1689b5520a62c773b11275c5bd325a04495f65c1233a844f13a07293539a88b8b787d91f33a4c40724ab6408bea3749e614755912f3e690e7710675d8e437c1c20ba863895700100),
  (227, 0xe27197aa88bda2557e44a5d0c051799c283fd72236c4946876602a9ab4aecd4e3714d6915cdd40119b1b5f62744ac634583b5930c515214ddf5a3257a0d81227dc8da60a7d6bd3bac72e73e03820cc7a0ebf867f08a13c31333ade2590632b1a752c5e8fda9e771893d4467cca82b69802e14b2d6119679d0f50cb6c45095485b76ec9b88053be05a9b0b2a742db645d24d56917c3ab0370b51c29107866d93d5607bcd10b438cb1890496c2ce1eb38aa88baf1d996f8184c848d2a30687520dcfac9516352f49b9836d7b4f1fadc10ca4bb476a9223133e9f658e41265b394c720100),
  (229, 0xe4724c39b726628fb2ce681358313dbaca590c676d34db7cae2cd48b9691605d6f659d9f6306b6a643a9d51aade0be3e0e57dc166c6accb8044ba3bb0f30bda19baa29a549c181c245a43a03715bc853939450c784dd320d12c94e70205f5e1f9007259e226e140bcd366b351566215c4d02e39889c47fd0b07aaf18dad177c347c0de55c68786c575971cd3d8b308611e955152921d8a74e2ab41a02364249c40bc3b4a4428b5d62a429ae12d197b79cf098ed7a7270538cb103ca23f2fdf82464880768885544f5a11b937690ab1787ed98c1b2ba8b48dd27d17335683bf2eac99730100)]
-- Trial division is defined by structural recursion so that it reduces in the kernel.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, i =>
    if n < i*i then n else if n%i=0 then i else trial n fuel (i+1)

private theorem trial_factor {n r : ℕ} (dvd : r ∣ n)
    (minimal : ∀ j : ℕ, 2≤j → j<r → ¬j ∣ n) (large : r*r ≤ n)
    (fuel i : ℕ) (lo : 2 ≤ i) (le : i ≤ r) (room : r < i+fuel) : trial n fuel i=r := by
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    have fits : i*i ≤ n := (Nat.mul_le_mul le le).trans large
    simp only [trial,not_lt.mpr fits,if_false]
    by_cases eq : i=r
    · subst i
      simp [Nat.mod_eq_zero_of_dvd dvd]
    · rw [if_neg (fun h => minimal i lo (by omega) (Nat.dvd_of_mod_eq_zero h))]
      exact ih (i+1) (by omega) (by omega) (by omega)

private theorem trial_prime {p : ℕ} (prime : p.Prime) (fuel i : ℕ) (lo : 2 ≤ i) :
    trial p fuel i=p := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [trial]
    split
    · rfl
    · split
      · rename_i hd
        exact (prime.eq_one_or_self_of_dvd i (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by omega)
      · exact ih (i+1) (by omega)


private def excluded (fs : List ℕ) (cut x : ℕ) : Bool :=
  let r := trial x x 2
  let q := x/r
  if r ≤ cut ∨ q ≤ r ∨ trial q q 2 ≠ q then true else
    (pairs (r::fs)).any fun de => tables.any fun row =>
      decide (2 ≤ row.1 ∧ row.1 ≤ 229 ∧ (de.1*q+de.2)%row.1=0)

private def selected : ℕ → List Table → List Table
  | _, [] => []
  | n, row::rows =>
    if n=0 then [] else if n%2=1 then row::selected (n/2) rows else selected (n/2) rows

private def exceptions (off hi : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => if off≤x ∧ x≤off+hi then 2^(x-off) ||| m else m) 0

private theorem no_exception {off hi i : ℕ} (xs : List ℕ) (absent : off+i ∉ xs) :
    (exceptions off hi xs).testBit i = false := by
  induction xs with
  | nil => simp [exceptions]
  | cons x xs ih =>
    have tail : off+i ∉ xs := by simp_all
    have different : off+i ≠ x := by simp_all
    change (if off≤x ∧ x≤off+hi then 2^(x-off) ||| exceptions off hi xs else exceptions off hi xs).testBit i=false
    split <;> rename_i h
    · rw [Nat.testBit_or,ih tail,Nat.testBit_two_pow,decide_eq_false (by omega : x-off≠i)]
      rfl
    · exact ih tail

private def blockSize : ℕ := 524288

private def tripleCheck (a b c selection : ℕ) (xs : List ℕ) : Bool :=
  let fs := [2,a,b,c]
  let top := 2000000000/(a*b*c)
  let start := c*c+1
  let rows := selected selection tables
  xs.all (excluded fs c) && (List.range ((top-start)/blockSize+1)).all fun k =>
    let off := start+k*blockSize
    let hi := min (blockSize-1) (top-off)
    let full := 2^(hi+1)-1
    let live := sieve c off (pairs fs) hi rows full
    (live &&& (full ^^^ exceptions off hi xs)) == 0

private theorem minFac_pair {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (lt : r < q) :
    (r*q).minFac = r := by
  have pos := rp.two_le
  have qpos := qp.two_le
  have pp := Nat.minFac_prime (show r*q ≠ 1 by nlinarith)
  have low := Nat.minFac_le_of_dvd rp.two_le (dvd_mul_right r q)
  have hd := pp.dvd_mul.mp (Nat.minFac_dvd (r*q))
  rcases hd with hd|hd
  · exact (rp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
  · have e := (qp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
    omega

private theorem triple_sound {a b c r q : ℕ} (rp : r.Prime) (qp : q.Prime)
    (cr : c<r) (rq : r<q) (abc : 0<a*b*c) (bound : a*b*c*r*q ≤ 2000000000)
    (size : 229^2 < 4*(2*(a*b*c*r*q))) {selection : ℕ} {xs : List ℕ}
    (checked : tripleCheck a b c selection xs = true) :
    ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
  let fs := [2,a,b,c]
  let x := r*q
  let hi := 2000000000/(a*b*c)
  have eqx : x.minFac = r := minFac_pair rp qp rq
  have eqtrial : trial x x 2 = r := by
    have rle : r*r ≤ x := Nat.mul_le_mul_left r (Nat.le_of_lt rq)
    have minimal : ∀ j : ℕ, 2 ≤ j → j < r → ¬j ∣ x := by
      intro j two small hd
      have h := Nat.minFac_le_of_dvd two hd
      omega
    have h := Nat.le_mul_of_pos_right r qp.pos
    exact trial_factor (dvd_mul_right r q) minimal rle x 2 (by decide) rp.two_le (by dsimp [x]; omega)
  have eqdiv : x/r = q := Nat.mul_div_cancel_left _ rp.pos
  have xle : x ≤ hi := (Nat.le_div_iff_mul_le abc).mpr (by dsimp [x]; nlinarith only [bound])
  have xlt : c*c < x := by dsimp [x]; exact Nat.mul_lt_mul_of_lt_of_lt cr (lt_trans cr rq)
  have unit : ∀ p : ℕ, 2 ≤ p → p ≤ c → ¬p ∣ x := by
    intro p two small hd
    have h := Nat.minFac_le_of_dvd two hd
    omega
  by_contra! bad
  have free : ∀ d e : ℕ, d*e=2*(a*b*c*r*q) → ∀ p : ℕ, 2≤p → p≤229 → ¬p ∣ d+e := by
    intro d e he p hp ht
    apply bad _ _ p he hp ht
    by_contra! hh
    have sq := Nat.mul_self_le_mul_self (show d+e≤229 by omega)
    have am : 4*(d*e) ≤ (d+e)*(d+e) := by simpa only [pow_two,mul_assoc] using four_mul_le_sq_add d e
    rw [he] at am
    omega
  have no : ∀ p : ℕ, 2≤p → p≤229 → ∀ de ∈ pairs fs, ¬p ∣ de.1*x+de.2 := by
    intro p hp hb de hde
    have he := pairs_sound fs de hde
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at he
    apply free _ _ _ p hp hb
    dsimp [x]
    calc
      _ = (de.1*de.2)*(r*q) := by ring
      _ = _ := by rw [he]; ring
  have last : excluded fs c x = false := by
    simp only [excluded,eqtrial,eqdiv,not_le.mpr cr,not_le.mpr rq,trial_prime qp q 2 (by decide),ne_self_iff_false,
      false_or,if_false,List.any_eq_false]
    intro de hd found
    obtain ⟨row,_,truth⟩ := List.any_eq_true.mp found
    obtain ⟨two,small,h⟩ := of_decide_eq_true truth
    have eq := pairs_sound (r::fs) de hd
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at eq
    apply free (de.1*q) de.2 _ row.1 two small (Nat.dvd_of_mod_eq_zero h)
    calc
      _ = (de.1*de.2)*q := by ring
      _ = _ := by rw [eq]; ring
  let k := (x-(c*c+1))/blockSize
  let off := c*c+1+k*blockSize
  let i := (x-(c*c+1))%blockSize
  have splitx : off+i=x := by dsimp [off,k,i,blockSize]; omega
  have ile : i ≤ min (blockSize-1) (hi-off) := by
    apply le_min
    · dsimp [i,blockSize]; omega
    · omega
  have ibit : (2^(min (blockSize-1) (hi-off)+1)-1 : ℕ).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  obtain ⟨xsok,blocksok⟩ := Bool.and_eq_true_iff.mp checked
  have absent : x ∉ xs := by
    intro hx
    have hh := List.all_eq_true.mp xsok x hx
    rw [last] at hh
    contradiction
  have all := List.all_eq_true.mp blocksok k (by
    apply List.mem_range.mpr
    change k < (hi-(c*c+1))/blockSize+1
    dsimp [k,blockSize]; omega)
  let hh := min (blockSize-1) (hi-off)
  let live := sieve c off (pairs fs) hh (selected selection tables) (2^(hh+1)-1)
  have alive : live.testBit i = true := sieve_keeps (pairs fs) (selected selection tables)
    (off:=off) (i:=i) (by simpa [splitx] using unit) ile ibit (by simpa [splitx] using no)
  have nx := no_exception (hi:=hh) (i:=i) xs (by simpa [splitx] using absent : off+i ∉ xs)
  have dead : live &&& ((2^(hh+1)-1) ^^^ exceptions off hh xs) = 0 := by
    exact eq_of_beq all
  have evaluated := congrArg (fun z : ℕ => z.testBit i) dead
  simp [Nat.testBit_and,Nat.testBit_xor,alive,nx,show (2^(hh+1)-1 : ℕ).testBit i=true from ibit] at evaluated

private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private def rightPrimes (a b : ℕ) : List ℕ :=
  primes.filter fun c => b<c ∧ a*b*c^3≤2000000000

private def leftPairs : List (ℕ × ℕ) :=
  primes.flatMap fun a => ((primes.filter fun b =>
    a<b ∧ a*b^4≤2000000000 ∧ !(rightPrimes a b).isEmpty).map fun b => (a,b))

private theorem prime_mem {v : ℕ} (lo : 3 ≤ v) (hi : v < 512) (p : v.Prime) : v ∈ primes := by
  have coverage : ∀ i : Fin 512, 3 ≤ i.val → Nat.Prime i.val → i.val ∈ primes := by decide +kernel
  exact coverage ⟨v,hi⟩ lo p


private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Group := ℕ × ℕ × List Row
private def rowPass (a b : ℕ) (v : Row) := tripleCheck a b v.1 v.2.1 v.2.2
private def groupPass (g : Group) : Bool :=
  (g.2.2.map Prod.fst == rightPrimes g.1 g.2.1) && g.2.2.all (rowPass g.1 g.2.1)
private def g3_5p0 : List Row := [(7,0x2ffffffffffff,[18941719,18651737,18112301,18085093,17306927,17207399,17106989,15758339,15719471,15126791,14924519,14808011,14301197,14159861,13789229,13716043,13472107,13344659,13241537,13091543,13059211,12750013,12536599,12529423,12510521,12389689,12151723,12016213,11859797,11518159,11040901,10560187,10271629,9826961,9548543,9373859,9256351,8920861,8852869,8815057,8594161,8468287,7845347,7747333,7654271,6675409,6644741,6294469,5746217,5655677,5608573,5432839,5057959,4888469,4766303,4632793,4494649,4307053,3939287,3725293,3578249,3553463,3542851,3478973,3288431,2695859,2472493,2422729,2269787,2231623,2119987,2064841,2064089,1534361,1425671,1389001,888079]),
  (11,0x2ffffffffffff,[12044491,11928491,11825017,11718121,11588677,11547649,11447563,11269931,10460381,10199851,10151857,9917833,9725759,9460567,9449441,9276913,9117781,9117593,8990501,8820067,8796251,8638057,8302037,7744031,7737599,7072433,6641051,6566639,6410959,6271469,5767147,5569183,4496209,3984187,3787319,3522353,3307669,2120563,1407961,411161]),
  (13,0x3b7ffffffffff,[10108717,9334219,9315871,8956589,8943049,8500133,7874359,6924811,6734237,6643657,6533719,6284543,6189683,5937559,5827163,5809543,5524643,5264209,5149021,4393247,4390291,4094971,3417419,3192509,3109991,2869639,2402921,2101279,1993729,1654229,1476467,1306583,910727,709019,695203,417763,205561,84283,48137]),
  (17,0x17fffffffffff,[7392157,7255099,7117949,7000453,6249563,6086723,5676751,5588581,5438557,5423333,5335181,5240581,4402039,3612227,3387187,3106823,3024481,2952227,2898811,2275817,2184073,1356529,1297147,1045883,986173,873893,566977,444293,202711,165301]),
  (19,0x3ef7fdfffffff,[6402581,6271849,6160573,6051841,5834533,5810843,5216137,4954673,4777601,4226143,3890813,3709627,3672343,3546401,3398443,3279433,3237419,3182611,3132457,3034937,2835563,2831293,2686337,2605651,2588459,2382901,2376947,2269459,1309279,1307953,1282979,1086881,1020211,644671,324047,135463,117263,31321]),
  (23,0x7ff7fffffeff,[5340847,4685689,4529753,3440201,3246821,2748943,2585563,1901027,1503091,1308287,1074119,800951,749029,421649,122623,54919]),
  (29,0x29df7fffffdff,[4466389,3190133,2659717,2078147,1936729,1876207,1849703,1732333,1693763,1572547,1316309,1196281,1028567,766747,339931]),
  (31,0x2b7fffffffbff,[4207297,3840877,3361783,2978093,2383603,2234909,2103163,1044889,879163]),
  (37,0x2abf7ffffffff,[3471511,2773481,2077721,2025773,1046371,672487]),
  (41,0x31efbfffefff,[3233299,2976923,2690099,2582551,2341069,2178797,2145289,1617643,1595383,359551]),
  (43,0x14c3dafffffff,[3014243,2800141,2757437,2027551,2017481,1726883,1488173,944497,814669,733819,327919,110489,53111,7373]),
  (47,0x81f4ffffffff,[2646283,2249231,2089909,1797743,1642681,1590833,679901,371929])]
private def g3_5p1 : List Row := [(53,0x288fbfff7fff,[1970161,1521167,1183067,771997,223241]),
  (59,0x505feffeffff,[1948579,1890019,1637039,1582129,1578139,1084333,920477,485449,377989,77899]),
  (61,0x201bbffdffff,[2152793,1842833,1667209,1629323,1620041,1459261,647681,165119]),
  (67,0x11377bfbffff,[1787587,1636307,1495831,1299271,1141687,636451,504737]),
  (71,0x6e7eadefffff,[1261537,1142093,1048891,624901,212263]),
  (73,0x20006fefffff,[1593667,728381,536903,206881]),
  (79,0x10105bedfffff,[1498711,1270901,1020559,860423]),
  (83,0xa973dbfffff,[1528099,1527419,1455067,1203271,1172989,305119,239977,188809]),
  (89,0x148fd5ffffff,[1342871,800159,667567]),
  (97,0x1006c7ffffb,[457547,89333]),
  (101,0x337f97bffff,[1164001,547207,430981,58441]),
  (103,0x240e5bfffff,[1085719,997457,871279,839233,757697,616579])]
private def g3_5p2 : List Row := [(107,0x80e0a6bfffff,[946199,769871,396181,112403]),
  (109,0x2857ffffff,[543503,503617,37657]),
  (113,0x2040bfbffff,[402371,237001,100979]),
  (127,0x8108fffffff,[839701,336967]),
  (131,0x10839cfffff,[959887,886891,678767,456571,292571]),
  (137,0x908e3ad7ffff,[933851,725383,470213]),
  (139,0x118f3fffff,[221093,81647]),
  (149,0xd0befffffb,[810107,496057]),
  (151,0x89efffff,[765209,711929,692077,581123,461561]),
  (157,0x7fdfffff,[816857,797089,752461]),
  (163,0x2aaf7ffff,[638303,480061,369079,302143]),
  (167,0xdbdfffff,[781577,156511,52937])]
private def g3_5p3 : List Row := [(173,0x5871effffb,[320101,148153]),
  (179,0x808a29bffff,[278363]),
  (181,0x89d37fffb,[530197,529583,229627,195271,48509]),
  (191,0x8298efffff,[621653,436871,181183]),
  (193,0x2011c3ffffb,[620491,491087,369581,153409]),
  (197,0x1010fffffb,[641579,444313,337639]),
  (199,0x801affffff,[427789,211889,39619]),
  (211,0x2117ff7ffb,[284117,202819]),
  (223,0x2021be3bffff,[434411,304433]),
  (227,0x20111ffffff,[449153,309851]),
  (229,0x10909fffffb,[534707,471301,366343,331327,64763]),
  (233,0x10210fbffdff,[326467,288787,196879])]
private def g3_5p4 : List Row := [(239,0x200a4e9ffff,[132287,69689]),
  (241,0x40090dcffffb,[481339,337021]),
  (251,0x8211037ffff,[416401,299197,170029]),
  (257,0x1000036effff,[420041,204431]),
  (263,0x10010147efffb,[438271,397763,279689,276763]),
  (269,0x2125bfffb,[346309,135673]),
  (271,0x807c33ffff,[377303,189479]),
  (277,0x100630fffff,[474037,461609,435983]),
  (281,0x1eb3bfff,[460331,253969,159097]),
  (283,0x1104031ffff,[355529]),
  (293,0x20012117ffff,[445259,303889]),
  (307,0x40010b75fffb,[386489,257921])]
private def g3_5p5 : List Row := [(311,0x200037ffff,[186413]),
  (313,0x110219327fff,[262699,146453]),
  (317,0x4020009f7fff,[133667,131023]),
  (331,0x253afbfff,[228953,219293]),
  (337,0x200069fffb,[326419,281647]),
  (347,0x901d0f7ffb,[371057,264427]),
  (349,0x1001617dfff,[276043,179917]),
  (353,0x410357ffff,[307193,237943,215333]),
  (359,0x800401bafffb,[148339]),
  (367,0x182fcfffb,[322363,243011,169307]),
  (373,0x11dfbbff,[352097,157931]),
  (379,0x8008843fffb,[189463])]
private def g3_5p6 : List Row := [(383,0x28680fffb,[287663,247243]),
  (389,0x420f7fff,[224737]),
  (397,0x320283fffb,[321961,274361]),
  (401,0x804bfffb,[320293,230507]),
  (409,0x161a3ffff,[311741,246557,191519]),
  (419,0x420887fff,[303701,226453]),
  (421,0x141b7ffb,[236051]),
  (431,0x800067fff,[192833]),
  (433,0x480000ac7ffb,[298891,286513]),
  (439,0x6dffff,[263521,254477]),
  (443,0x10397bfff,[285161,236293,219941]),
  (449,0x6bffff,[267647,266477])]
private def g3_5p7 : List Row := [(457,0x657fff,[244721,217253]),
  (461,0x7fdfb,[280523,256829]),
  (463,0x221fffb,[248431,232073]),
  (467,0x400a7ffb,[238955]),
  (479,0x400b2ffb,[266993]),
  (487,0x20484ffd,[252009]),
  (491,0x221affb,[253229,250583]),
  (499,0x201fff,[266239,263071]),
  (503,0x804207fb,[255205]),
  (509,0x1ef9,[261873,260179])]
private def g3_5 : List Row := g3_5p0 ++ g3_5p1 ++ g3_5p2 ++ g3_5p3 ++ g3_5p4 ++ g3_5p5 ++ g3_5p6 ++ g3_5p7
private def g3_7p0 : List Row := [(11,0x3f3ffffffffff,[8629351,8580521,8229481,8020021,7926539,7171271,6946081,6723649,6227251,6163079,5590679,5575879,5471051,5468711,4993511,4927961,4746629,3895541,3302809,3237719,2426089,2147339,2000479,1885139,1732019,1518491,1026779,586351,256801,236899]),
  (13,0x1f7ffffffffff,[7108307,7026137,6911497,6749173,6533207,6432973,5729963,5473927,5364707,5275553,5240087,5090417,4944353,4882063,4832687,4711387,4705087,4072207,3885857,3881803,3629903,2956477,2554273,2145083,1902787,1834073,1279627,1026863,782447,749867,36247]),
  (17,0x3dffbffffffbf,[5493287,5333957,5081897,4405783,3882533,3878353,3873227,3818627,3796957,3715447,3112247,2992117,2754967,2668993,2663383,2617843,2512837,2456933,2403253,2197967,1793017,1126483,1055203,607393,132943]),
  (19,0x77bfdfffff7f,[4157969,3659171,3585391,3118231,3106451,2999179,2854991,2633549,2603149,2396671,2234509,2209819,2141801,2040431,943829,388079]),
  (23,0x173effffffeff,[3540883,3433753,2935783,2871797,2645723,1470737,1392367,1103897,628543,343897,272933]),
  (29,0x2c0b7fffffdff,[3123089,3074381,2904871,2454289,2200811,1894141,1707019,1505369,1488671,1312079,1162039,896309,884509,271499]),
  (31,0x159fffffffbff,[2821339,2699779,2606371,2200631,2093381,1959929,1784539,1561561,1197629,1086251,766379,673201,615059,584809,507901]),
  (37,0xc2f8bffff7ff,[2537027,2120273,1930813,1814003,1340057,1121987,845953,701167,653977,87517]),
  (41,0x4fb4f6ffefff,[2305111,2134261,1928629,1770031,1100479,723269,494699]),
  (43,0x111b2fbffdfff,[1987477,1683677,1307093,174103]),
  (47,0x3025f27efbfff,[1847257,1578593,1561277,908543,564463,480307,377173,304093]),
  (53,0x1b853f3ff7fff,[1793537,1596983,1467107,995993,749677])]
private def g3_7p1 : List Row := [(59,0x8812fffeffff,[1211461,1044079,908231,885091,800881,691861]),
  (61,0x30c83ffdffff,[1560851,1463681,838771,617359,391151,260761,239531]),
  (67,0x2a71dfbfff7,[1314413,828127,270703,264577]),
  (71,0x204a2b5a7ffff,[1160591,1002719,411239]),
  (73,0x24120fefffff,[1056637,443687,244877]),
  (79,0x4201df5fffff,[1006081,425069,175031,147661]),
  (83,0x20cddbfffff,[971647,684427,610873,392323]),
  (89,0x43cf7fffff,[839029,615781,297881]),
  (97,0x21401a03ffff7,[257167]),
  (101,0x2288b1ffffff,[454339,87691,65141]),
  (103,0x4010dbfffff7,[447973,392153]),
  (107,0x200557fffff,[393257,324937,275503,159323,41257])]
private def g3_7p2 : List Row := [(109,0x2104227ffff7,[671831,488329]),
  (113,0x6180bffffff,[733517,522113]),
  (127,0x120022fffff7,[371863,185477]),
  (131,0x4658fbffff,[435181,238531]),
  (137,0xa21effff7,[652523,389783,157147,89963,51133]),
  (139,0x5067edfff7,[286109,56591]),
  (149,0x1802f5ffff7,[527141,414959,357881,235751]),
  (151,0x33008dffff7,[520159,90089]),
  (157,0x8600b61fffff,[511867,373943,357547,177313]),
  (163,0x8000fbeffff,[450893,391273,206413]),
  (167,0xa1ef7ff7,[473327,109357,80783]),
  (173,0x20405c1fdfff,[229547,147947])]
private def g3_7p3 : List Row := [(179,0xc004237f7ff7,[169739,106451]),
  (181,0x128875ffff,[457979,96211]),
  (191,0x422dfffff,[350551,331871,247769,173479]),
  (193,0x20805865fff7,[407237,287377]),
  (197,0x72cf7ff7,[465163,398173,78493]),
  (199,0x612fffff,[90121,45541]),
  (211,0x401034fbfff,[263141,44549]),
  (223,0xabbffff,[418597,409187,371957,104417]),
  (227,0x82001c1ffff7,[248663,212533]),
  (229,0xa08fefff7,[267721,178259,172441]),
  (233,0x21177fff7,[364957,170123,137143]),
  (239,0x400066fffff,[185371,128761])]
private def g3_7p4 : List Row := [(241,0x40376fff7,[209381,71341]),
  (251,0x24026ffff7,[240931,139921]),
  (257,0x20ad9fff7,[353527,347843]),
  (263,0x2022f7fff,[270463,79087]),
  (269,0x20040116efff7,[220889,133369,107881]),
  (271,0x4400055ffff,[216449,112921]),
  (277,0x200077dfff,[165703]),
  (281,0x10246deff7,[119129]),
  (283,0x234f7dff7,[321173,117083,83597]),
  (293,0x20000448bfff7,[118663,112037]),
  (307,0xa137ffff,[307337,258287]),
  (311,0x8000297ffff,[284051,202129,166259])]
private def g3_7p5 : List Row := [(313,0x24c3ffff,[147977]),
  (317,0x8000018b7ff7,[283273,125503]),
  (331,0x4103006efff,[281251,247901]),
  (337,0x800459dfff,[232663,230947]),
  (347,0x44dac5ff7,[164093,151313]),
  (349,0x40000447afff,[178681,148781]),
  (353,0x44000963ff7,[169667]),
  (359,0x309dff7,[155581,134221]),
  (367,0x4c9eff7,[183397]),
  (373,0x2011000cee7f7,[197203,171673]),
  (379,0x410049fff7,[234601,211051]),
  (383,0x144915fff,[246497])]
private def g3_7p6 : List Row := [(389,0x4e7ff7,[153619]),
  (397,0x1000047ff5,[209823,168653]),
  (401,0x10437ff7,[224251,209221]),
  (409,0x2a94ff7,[191551]),
  (419,0x200fff7,[182759]),
  (421,0x47ff7,[221989,180911]),
  (431,0x10254bf7,[189881]),
  (433,0x399bf7,[198427,197257]),
  (439,0x20b7f5,[198629,195271]),
  (443,0xd7ff,[212557,198257]),
  (449,0x20ff7,[203219])]
private def g3_7 : List Row := g3_7p0 ++ g3_7p1 ++ g3_7p2 ++ g3_7p3 ++ g3_7p4 ++ g3_7p5 ++ g3_7p6
private def g3_11p0 : List Row := [(13,0x177f3ffffffff,[4299341,4169279,3952561,3415169,3253079,3242311,3080029,2980331,2781809,2708729,2559299,2355809,2320579,2121631,1834669,1777129,1492339,1417109,1382131,1129781,908951,611269]),
  (17,0xf5ffdfffffbf,[3321599,3150401,3002101,2757259,2512339,2511709,2364091,2191039,1899181,1765831,1754761,1568911,1301099,1291721,991391,965581,721219,663401,365311,347041]),
  (19,0xdfdfffffff7f,[3130513,3000167,2590457,2499163,2427097,2222243,1902707,1732327,1565197,1479097,1408313,1199683,1010143,1009667,922723,437753,387773,343547]),
  (23,0xa6eafdffffff,[2473729,2196449,2180639,2165131,2029529,1731061,1646959,1125109,1095499,849691,844409,416671,326969,299449,209081,59239]),
  (29,0x11217bbfffdff,[1817723,1683307,1679893,1406173,1214153,609097,338267,90823,5143]),
  (31,0xcdffefffbef,[1798553,1786243,1631057,1516727,984047,976637,697733,383093,242537]),
  (37,0x380443fbfffff,[1588159,1536289,1424461,964339,597841,516179,319541,229661]),
  (41,0x6a9ffd7efef,[993703,872533,780257,467237]),
  (43,0x107ffffdfef,[1379341,1037879,664289,577939,575749,507461,487261,391159,118229]),
  (47,0x2055f7fbfff,[881351,786179,771499,632711,511541,474629,286309]),
  (53,0x1abfff7fef,[1105411,925321,849721,472051,366449]),
  (59,0x1545177affff,[944147,688297,637183,450493,249187,93493])]
private def g3_11p1 : List Row := [(61,0x8108fffdffef,[812533,597643,460987,183047,106537]),
  (67,0x20283cf7bffef,[671501,242329]),
  (71,0x20058dfa7ffff,[614683,542177,310567]),
  (73,0x20a052aefffff,[780469,688151,586499,362261,71551]),
  (79,0x120cdedfffef,[613373,340217,97193]),
  (83,0x200848cabffef,[720619,378109,44279]),
  (89,0x8242a3cffef,[540437,492293,329603,175163]),
  (97,0x2401082dffff,[307381,164371]),
  (101,0x200b011bfffef,[465887,446357,338717]),
  (103,0x100609f7ffef,[138209,102841,101719]),
  (107,0x1000002fe7fff,[413759,118669,19801]),
  (109,0x20020fffffff,[447823,277133,210367])]
private def g3_11p2 : List Row := [(113,0x8577fffef,[522569,490951,403639,159451,33389]),
  (127,0x802225bdffef,[92279,72421]),
  (131,0x130977ffef,[182197,128213]),
  (137,0x20200befffef,[419429,231241,92231,41291]),
  (139,0x61dfffef,[260527,176507,61007]),
  (149,0xd1bbf7ef,[149033,139117,123737]),
  (151,0x40155fdfef,[231643,200903]),
  (157,0x40acffffef,[302801,150971]),
  (163,0x200037dffef,[135329,60919]),
  (167,0x183effef,[161911,97549]),
  (173,0x10144ebffef,[307001,67559]),
  (179,0xc37ffef,[256423,200597,111187])]
private def g3_11p3 : List Row := [(181,0x9208fffef,[273233,122777]),
  (191,0x880af7fff,[252013,234317]),
  (193,0x21cbb7fef,[116009,84601,67591]),
  (197,0x1080000dcfbff,[302041,244921,169069,112181,57119]),
  (199,0x48f2dfef,[303713,257797]),
  (211,0xaeddffef,[81703,54787]),
  (223,0x10a401affef,[133249,82079]),
  (227,0x59bffff,[148339,104309]),
  (229,0x883bffef,[131947]),
  (233,0x417dffef,[170441,117151,106949]),
  (239,0x1000042db7fef,[220037,203173]),
  (241,0x800140af7fef,[96217])]
private def g3_11p4 : List Row := [(251,0x179ffef,[115147,99647]),
  (257,0x155bffef,[187741,115861]),
  (263,0x4011f7fef,[152729,78431]),
  (269,0x20439ffff,[151223,102043]),
  (271,0x51bbfed,[205027,201083]),
  (277,0x10097ffef,[155209,122741]),
  (281,0x8003f3fef,[128287]),
  (283,0x42000903ffed,[141551,106751]),
  (293,0x41005463fef,[178291,126961]),
  (307,0x200202af7ff,[164971,121879,106681]),
  (311,0x4401102ffed,[194413,123467]),
  (313,0x1097b7ef,[184601,180259])]
private def g3_11p5 : List Row := [(317,0x1088b3fff,[149551,129419]),
  (331,0x2000004073fef,[133223]),
  (337,0x10effef,[172219]),
  (347,0x947fef,[170341,145589,140509]),
  (349,0x4010135def,[161053,150173]),
  (353,0x20741fef,[158029]),
  (359,0x1b7ef,[129197]),
  (367,0x200000d7fef,[153679,145699]),
  (373,0x1183bef,[141629]),
  (379,0x400100003eef,[153247]),
  (383,0x25bef,[155509]),
  (389,0x1043ed,[155657])]
private def g3_11 : List Row := g3_11p0 ++ g3_11p1 ++ g3_11p2 ++ g3_11p3 ++ g3_11p4 ++ g3_11p5
private def g3_13p0 : List Row := [(17,0x118bdffffffbf,[2542517,2475373,2206343,2029067,1923367,1827493,1710623,1554493,1029563,930487,469867,237613]),
  (19,0x3a27fffffffdf,[2460919,2324299,2180881,1971329,1956379,1793791,1722881,1601969,1577309,1000061,570121]),
  (23,0xa235fffffedf,[2192653,2130263,1821373,1803673,1760543,1450073,1315297,1017787,446483,370913,132577,48427]),
  (29,0x4b873ffffdff,[1752319,1732711,1571389,1026761,873671,340771,139729,134681,19139]),
  (31,0x30fe7ffffbdf,[1283341,1233629,1159189,1066099,992729,710911,640121,587459,334519,334361,184309]),
  (37,0x240ca93fff7df,[837797,491747,237623,148303]),
  (41,0x822a8fffffdf,[1065809,492071,291451,171841]),
  (43,0x4a37effdfdf,[697237,563263,475217,399977,292993]),
  (47,0x672ffffbfdf,[961733,871183,812993,468733,150197,45323]),
  (53,0x90099fbf7fdf,[866363,848423,646837,443543]),
  (59,0x2a8fffeffdf,[698641,552179,456349]),
  (61,0x256fbdffff,[508889,335719,282229,118411,48319])]
private def g3_13p1 : List Row := [(67,0xad6bbbffdf,[305897,226823]),
  (71,0x24257f7ffdf,[503479,26321]),
  (73,0x54069efffdf,[642127,541147,265537,191617,191483,145207,140423,102317]),
  (79,0x8301fdeffdf,[342029,119039,33349]),
  (83,0x8afbfffdf,[546433,504677,207017]),
  (89,0x10597fffdf,[488249,483839,416839]),
  (97,0x1002b248fffdf,[225767,91327]),
  (101,0x48119ffffdf,[382751,171811,149771]),
  (103,0x64bf7ffff,[443953,109717,40087]),
  (107,0x2a3b77fff,[351523,136957,101173,14753]),
  (109,0x600475bffdf,[319369,262679,116201]),
  (113,0x11397ffdf,[328267,249923])]
private def g3_13p2 : List Row := [(127,0x804215dffdf,[115397,98533,21163]),
  (131,0x1effffff,[302189,208381,28871]),
  (137,0x95fffdf,[204803,135073]),
  (139,0x10056ffffdf,[294059,221891,179549,164911]),
  (149,0x1a3fffdf,[328589,192529]),
  (151,0x3904fffdf,[226529,161009]),
  (157,0x28031882ffff,[221213,71987]),
  (163,0x241ccefdf,[255677,76913]),
  (167,0x9107ffdf,[190847,158773]),
  (173,0x2217ffddf,[204133,160817,140993]),
  (179,0x80662ffdf,[132619,79381]),
  (181,0x100400adffdf,[277919,160271])]
private def g3_13p3 : List Row := [(191,0x8a2367bfff,[259319,180811,86311]),
  (193,0x181fffdf,[226783,88747]),
  (197,0x4937ffff,[225257,204023,125897]),
  (199,0xd241f7fdd,[97711]),
  (211,0x2261e7fdf,[193811,107069]),
  (223,0x1baffdf,[200003,156523,119783]),
  (227,0x1000099dffdf,[189097,89393]),
  (229,0x3121fffdf,[161419,96409]),
  (233,0x123209efdf,[185917,154877]),
  (239,0x40013bfdf,[180881]),
  (241,0x40000d5bfdf,[155251,108811]),
  (251,0x200040227bfdf,[194771,135491])]
private def g3_13p4 : List Row := [(257,0xc00affff,[179623,179063,165317]),
  (263,0x6004056bfff,[115343,101987]),
  (269,0x235bbfdf,[129121,91601]),
  (271,0x3a2dfdf,[94331]),
  (277,0x1043ffff,[116617,90043]),
  (281,0x222808bfdf,[167339,93101]),
  (283,0x73afdf,[149393]),
  (293,0x8002447fdf,[147083,104117]),
  (307,0xb86fdf,[158597,140003]),
  (311,0xddfdf,[151651,110731]),
  (313,0x477fdd,[136447,124633]),
  (317,0x10000204efdd,[149403,112333])]
private def g3_13p5 : List Row := [(331,0x9ffdf,[125101,109981]),
  (337,0x80a5fdd,[]),
  (347,0x840867df,[142997,133583]),
  (349,0x20114fdf,[144581,137749]),
  (353,0x28bfdf,[134557,128393]),
  (359,0x24fdf,[134801]),
  (367,0x4427df,[139033,136337])]
private def g3_13 : List Row := g3_13p0 ++ g3_13p1 ++ g3_13p2 ++ g3_13p3 ++ g3_13p4 ++ g3_13p5
private def g3_17p0 : List Row := [(19,0x9fffffffff,[2029319,1779091,1759621,1409701,1317049,1213621,199349,31741]),
  (23,0x863effffffff,[1628267,1616983,1239527,709927,512513]),
  (29,0x8a76ff7ffdbf,[1289989,1192879,1107311,730109,175639]),
  (31,0x9e43dfffbbf,[714811,595549,429089,258611,258061]),
  (37,0x91bffbf7bf,[761377,733657,622087,247097,94543]),
  (41,0x440c7effefbf,[686419,585499,584491,108071,53149]),
  (43,0x537fffdfbf,[764843,565457]),
  (47,0x100643fffbfff,[766043,372067]),
  (53,0x20c5467b7fbf,[709853,654767,177083,9227]),
  (59,0x1005567effbf,[636109,577751,406789]),
  (61,0x560aedffbf,[570701,481711,376169]),
  (67,0x8b0dfbffbf,[263257,119893,27773])]
private def g3_17p1 : List Row := [(71,0x13505e7ffff,[475421,324361,108179]),
  (73,0x11595efffbf,[468613,368227,217927,187897]),
  (79,0x2200fcfffbf,[458761,313301,310969]),
  (83,0x2040020bfffff,[157783,105467]),
  (89,0x2440163ffff,[333821,192811]),
  (97,0x2029afffff,[361343,300887,21587]),
  (101,0x3020c6affbf,[147941]),
  (103,0x843f7ffbf,[347143,80513]),
  (107,0x410119e7fbf,[286997,242173]),
  (109,0x3a96fffbf,[351331,343169,205081]),
  (113,0x491067ffbf,[103723,59203]),
  (127,0x4001308fffbf,[161113,104287])]
private def g3_17p2 : List Row := [(131,0x400043fdffbf,[72679,52181]),
  (137,0x40b3ffbf,[191717,74453]),
  (139,0x32ffffbf,[219911,145661]),
  (149,0x8801963f7bf,[213319,76511]),
  (151,0x4a1fffbf,[147659,79549]),
  (157,0x195fffbf,[171253]),
  (163,0x8003ad2fbf,[142277,96233]),
  (167,0x1000201bffbf,[195047,156943,84047]),
  (173,0x5a4bdfbf,[211067,184747,116003]),
  (179,0x361f7bf,[118171,115571,47609]),
  (181,0x1000a57fbf,[204851,149449]),
  (191,0x110c8affbd,[155171])]
private def g3_17p3 : List Row := [(193,0x20020f7fbf,[113717,82903]),
  (197,0x4005cc7fbf,[135167]),
  (199,0x45bffbf,[139439,130441]),
  (211,0x820967fff,[171991,167309,55721]),
  (223,0x1000213f7ff,[143863,87323]),
  (227,0x20000bdbfbf,[172157,147517]),
  (229,0x1010cadfbf,[143531,139991]),
  (233,0x816ffbf,[125857,73427]),
  (239,0x28543fff,[99871,86951,75979]),
  (241,0xc0200187fbf,[64501]),
  (251,0x1057bfff,[138059,130199,78259]),
  (257,0x8000337fbf,[106133,69733])]
private def g3_17p4 : List Row := [(263,0x28a7fbf,[102803,86657]),
  (269,0xa00483fbf,[86579,81371]),
  (271,0x4087fff,[105269,90019]),
  (277,0x8173ebf,[118147,95377]),
  (281,0x8000053fbf,[136879,133781,114641]),
  (283,0x8305b7bd,[84587]),
  (293,0x41400dfbf,[123427,100007]),
  (307,0x100263fbf,[118747,103487]),
  (311,0x8bbbf,[111439]),
  (313,0x401abbf,[108793]),
  (317,0x100867bf,[122917]),
  (331,0x30fbf,[116279,114031])]
private def g3_17p5 : List Row := [(337,0x2bf,[116047,114683])]
private def g3_17 : List Row := g3_17p0 ++ g3_17p1 ++ g3_17p2 ++ g3_17p3 ++ g3_17p4 ++ g3_17p5
private def g3_19p0 : List Row := [(23,0x18815bfffffff,[1217309,1194559,1163779,1140661,1131271,1046039,929791,920749,298589,101861]),
  (29,0x307cdf7ffd7f,[1168213,997453,935677,711223,706763]),
  (31,0x1254679ffff7f,[892813,672857,599647,578483,262337]),
  (37,0x577f7f7ff,[628021,358901,131849]),
  (41,0x100023bffff7f,[750097,632057,413377,10687]),
  (43,0x1204efffdfff,[531841,79241]),
  (47,0x5a3f3b7bf7f,[745111,528631,313459,272611,167891]),
  (53,0x38915e7f7f,[495191,349589,164201,36089]),
  (59,0xc797cffff,[432787,354077]),
  (61,0x357b7dff7f,[163313,159463,68437]),
  (67,0x21016bffff7f,[520381,337481,311221,142741,62969]),
  (71,0x20882f2b7ffff,[208363,130153,27427])]
private def g3_19p1 : List Row := [(73,0xd7cfffff,[392629,147941,11821]),
  (79,0x2003ad7ff7f,[243583,83617]),
  (83,0x15389fff7f,[301831,56839]),
  (89,0xf4b7abf7f,[332303,85237]),
  (97,0xffff7f,[286529,245129,135589]),
  (101,0x100491feff7f,[126913,65687]),
  (103,0x809987fffff,[318671,221059,159361]),
  (107,0x40425fffff,[232451,143791,113761]),
  (109,0x64bdff77f,[286283,282773]),
  (113,0x853ef7ff,[54541,39671,34651]),
  (127,0x1812141f7f7f,[188339,143879]),
  (131,0xb59ff7f,[87743,66107])]
private def g3_19p2 : List Row := [(137,0x404aa7ff7f,[220411,98011]),
  (139,0xe11eff7f,[233747]),
  (149,0x30c3ff7f,[147967,125927]),
  (151,0xd5ef77f,[156857,156433]),
  (157,0x8001c992f77f,[145711,56629]),
  (163,0x371ddf7f,[213119,106661,51419]),
  (167,0x2173f77f,[128651,52051]),
  (173,0x14005057fd7f,[179759]),
  (179,0x21223df7f,[182527,133697]),
  (181,0x1013bff7f,[190903,54983]),
  (191,0x677df7f,[171823,58403]),
  (193,0x4001033ffff,[169831,93739])]
private def g3_19p3 : List Row := [(197,0x1897777f,[76931,60551]),
  (199,0x1d17f7f,[165947,135127]),
  (211,0x40a0866f7f,[161597,97693]),
  (223,0x592fe77f,[155609,68171]),
  (227,0xa0015df7f,[136751,66239]),
  (229,0x4103aff7f,[115547,75773]),
  (233,0x1efd7f,[107599,66259]),
  (239,0x15e4fff,[142067,58517]),
  (241,0x4a3ff7f,[122737,103463]),
  (251,0x800046ff7f,[98993,69257]),
  (257,0x237df7f,[125821,84481]),
  (263,0x40487d7f,[132371,114809])]
private def g3_19p4 : List Row := [(269,0x113777f,[115603,97403]),
  (271,0x109f77f,[125597,93287]),
  (277,0x1013bf7d,[103111]),
  (281,0x1002046bb7f,[123197]),
  (283,0x2522f7f,[109049,89459]),
  (293,0x44b77f,[87881]),
  (307,0x90377f,[107201,100649]),
  (311,0x40de7f,[104527,102367]),
  (313,0x8000008977f,[104681]),
  (317,0x80357f,[104549])]
private def g3_19 : List Row := g3_19p0 ++ g3_19p1 ++ g3_19p2 ++ g3_19p3 ++ g3_19p4
private def g3_23p0 : List Row := [(29,0x20519be7ffdff,[855221,719291,466709,456811,59491]),
  (31,0x40fa6dfffaff,[883681,642839,345221,188099,126029,31039]),
  (37,0x145f7ffeff,[689827,653957,210503,187393,109163]),
  (41,0x90b6edffeeff,[437231,375211,176311,96779]),
  (43,0x40a4b5fbdeff,[319933,315727]),
  (47,0x905f77beff,[538787,506017,169177,110833]),
  (53,0xc9bfd7eff,[489947,448087]),
  (59,0x51027efeff,[330271,190471]),
  (61,0x2002b2bafeff,[255271,174469,138191,110581]),
  (67,0xc5bbffff,[424093,355087,59083,34877]),
  (71,0x997e7feff,[342971,233911]),
  (73,0x2801912ffeff,[254027,73357])]
private def g3_23p1 : List Row := [(79,0x1e4cffeff,[349691,246349,52699]),
  (83,0x20200d1ffeff,[109817,38833]),
  (89,0xdc34dfeff,[128591,128321]),
  (97,0x8047ffeff,[260047,143063,21977]),
  (101,0x880fb7deff,[216199,215279,73319]),
  (103,0x937beff,[151267,50023]),
  (107,0x41cf7eff,[162977,156467]),
  (109,0x462ffffff,[198131,83621,43399]),
  (113,0x8008023f7eff,[247607,164953,145213]),
  (127,0x28f7eff,[143027]),
  (131,0x82ff7ff,[158201,115259,94249]),
  (137,0xadffeff,[196657,27737])]
private def g3_23p2 : List Row := [(139,0x3146feff,[98179]),
  (149,0x301f7eff,[114161]),
  (151,0x39e3feff,[101671,85781,25261]),
  (157,0x1c51feff,[29303]),
  (163,0x96eeff,[49367]),
  (167,0x200006b2feff,[90227,87847]),
  (173,0xa57beff,[91303,56533]),
  (179,0x2006feff,[134371]),
  (181,0x4187eff,[154051,82111]),
  (191,0x8004d7eff,[120119,104849]),
  (193,0x2000a1feff,[53773]),
  (197,0x297beff,[139613,138367])]
private def g3_23p3 : List Row := [(199,0x99fefd,[136399,92479]),
  (211,0x1002beff,[89599,57781]),
  (223,0x10eb6ff,[69493,62057]),
  (227,0x997eff,[125497,83857]),
  (229,0x475eff,[53071]),
  (233,0x100000115bcff,[118583]),
  (239,0x14815eff,[88511]),
  (241,0x733eff,[85451,68489]),
  (251,0x11deff,[75401,70001]),
  (257,0x2800b6ff,[110153,79283]),
  (263,0x100084c1eff,[84523,79693,70097]),
  (269,0x4013eff,[103769,76259])]
private def g3_23p4 : List Row := [(271,0x41abeff,[104239,89819]),
  (277,0x4003aff,[99713,95833]),
  (281,0x101eff,[102919,98299]),
  (283,0x1136fd,[80833]),
  (293,0x20000efd,[91557,90157]),
  (307,0x88d,[94357])]
private def g3_23 : List Row := g3_23p0 ++ g3_23p1 ++ g3_23p2 ++ g3_23p3 ++ g3_23p4
private def g3_29p0 : List Row := [(31,0x43018b77f9ff,[365887,342197,210527,196813,78457,68863]),
  (37,0x200120ffff5ff,[498881,3001]),
  (41,0x140bf7ffdff,[530107,515873,197303,165953]),
  (43,0x12008a3fddff,[46829,35741]),
  (47,0x4494407fbdff,[480019,367291,245711,186649]),
  (53,0xa02fc7fff,[373019,310579,179969,144401]),
  (59,0x1003128efdff,[241343,173737]),
  (61,0x4087ebdfdff,[269777,73453,6133]),
  (67,0x201a4f9fdff,[206251,187309,84181]),
  (71,0x188b77dff,[323123,274333,18143]),
  (73,0x100432ffdff,[160981,39019]),
  (79,0x21209016bdff,[233323,221693,125303])]
private def g3_29p1 : List Row := [(83,0x1106aafdff,[238981,175141,158671]),
  (89,0xa1266ffff,[186587,130463]),
  (97,0x8223afdff,[73679,32299]),
  (101,0x300135ffff,[84347,42743]),
  (103,0x1bffdff,[140149,44279]),
  (107,0x410003e7dff,[135329,20011]),
  (109,0xaa8fdff,[132893,80153,37663]),
  (113,0xdf7fdff,[201809,64769]),
  (127,0x80a02addff,[135581]),
  (131,0x467fdff,[101747,47363]),
  (137,0x280cefdff,[75991,70579]),
  (139,0x10002b6fdff,[131023,41357])]
private def g3_29p2 : List Row := [(149,0x10fdf7ff,[61687,58687]),
  (151,0x84cd5dff,[66373,29167]),
  (157,0x4187fdff,[134611,120899]),
  (163,0x526fdff,[59321,55229]),
  (167,0x20060fdff,[109141]),
  (173,0x401cddff,[115859]),
  (179,0x4227dff,[109147,53387]),
  (181,0x4001c75dff,[96847,82163]),
  (191,0x20981bcdff,[59167,38867]),
  (193,0x5ddff,[86929,60521]),
  (197,0x18000fdff,[44491]),
  (199,0x200001ddff,[109547,98723,93703])]
private def g3_29p3 : List Row := [(211,0x8000040fdff,[101477,84787]),
  (223,0x2000000491dff,[92269]),
  (227,0x10af9ff,[86041]),
  (229,0x200009c3dff,[97637]),
  (233,0x28fdfd,[76621,70061]),
  (239,0x185dff,[66233]),
  (241,0x2000080008dff,[93073,58493]),
  (251,0x1cdff,[81467,68377]),
  (257,0x404001dff,[87539,79039]),
  (263,0x87dff,[71321,70859]),
  (269,0x2797f,[81173]),
  (271,0x4000a5fd,[79727,77513])]
private def g3_29p4 : List Row := [(277,0x1c0fd,[76831]),
  (281,0x18fd,[79617]),
  (283,0x17f,[80929,80599])]
private def g3_29 : List Row := g3_29p0 ++ g3_29p1 ++ g3_29p2 ++ g3_29p3 ++ g3_29p4
private def g3_31p0 : List Row := [(37,0x491d3bfff3ff,[558301,521231,464591,304301,272351]),
  (41,0x40685dffebff,[426053,360517,253993,140677]),
  (43,0x201016f7fdbff,[337891,211621,43789]),
  (47,0x2161f5bbbff,[426401,30631,10919]),
  (53,0x14df7bff,[381721,361159,110261]),
  (59,0x5e77e7bff,[153347,73883,19213]),
  (61,0x201803f8fbff,[225217,75353,59447]),
  (67,0x1021d226bfbff,[213641,171739,144271]),
  (71,0x220657fbff,[211493,126253]),
  (73,0x52547fbff,[273971,108359,62921]),
  (79,0x245df7bff,[239803,231883]),
  (83,0x10006097bbff,[168089,57641,15601])]
private def g3_31p1 : List Row := [(89,0x1a60dffff,[142523,78517]),
  (97,0x4000206dfbff,[172871,9539]),
  (101,0x14001086dfbff,[125513,113293]),
  (103,0x31ffbbff,[189769,123961]),
  (107,0x1801bbbff,[57311,41189]),
  (109,0x401affbff,[195413,83693,58787]),
  (113,0x1a6ffbff,[101081,24109]),
  (127,0x20012dffff,[132059,99691,75821]),
  (131,0x900dc3bff,[110753,67787,32143]),
  (137,0xc8000587bff,[139721]),
  (139,0x2005c6fbff,[152183,97453]),
  (149,0x101af3ff,[104647,89527])]
private def g3_31p2 : List Row := [(151,0x6fdd3ff,[64663,45497]),
  (157,0xa018fbff,[105971]),
  (163,0x803dabff,[109391,84919]),
  (167,0x2601fbff,[107119,67651]),
  (173,0x80b5f3ff,[88499,77521]),
  (179,0x29075b3ff,[111547,108193]),
  (181,0x44084f3ff,[75017]),
  (191,0x40efbff,[92747,68947]),
  (193,0xb8bbff,[71941,71789,53881]),
  (197,0x1028493ff,[40349]),
  (199,0x486bbff,[60913,54787]),
  (211,0xe00283bfd,[68863])]
private def g3_31p3 : List Row := [(223,0x200042b3ff,[66821]),
  (227,0x389bff,[79369,69359]),
  (229,0x126bbff,[90263,70747]),
  (233,0x40406e9ff,[83029,64241]),
  (239,0x4509bff,[61097]),
  (241,0x4090b3ff,[76873,58393]),
  (251,0x1733fd,[81373,65617]),
  (257,0x100019203fd,[78669,68309]),
  (263,0x400bff,[74251,71129]),
  (269,0x1aff,[77677]),
  (271,0x2131bd,[77243]),
  (277,0x8025d,[76759])]
private def g3_31 : List Row := g3_31p0 ++ g3_31p1 ++ g3_31p2 ++ g3_31p3
private def g3_37p0 : List Row := [(41,0x11fffc7ff,[53531,2531]),
  (43,0x20d8c7fd7ff,[220933,167303,119923]),
  (47,0x3e2fb7ff,[316313,287407,118483]),
  (53,0x2a04004ef77ff,[235457,209327]),
  (59,0x100207d7f7ff,[281761,254459,196039]),
  (61,0x31c7df7ff,[274019,224239,43961]),
  (67,0x183d73f7ff,[213407,106193]),
  (71,0x10457f7ff,[136769,98381]),
  (73,0x47f7ff,[183143,102127]),
  (79,0x36df77ff,[193009,174089,144241]),
  (83,0x2000237f7ff,[212983,207167,124433]),
  (89,0x80441112f7ff,[126541,121879])]
private def g3_37p1 : List Row := [(97,0x11029f7ff,[113467]),
  (101,0x4505df7ff,[142759,69799,45329,22639]),
  (103,0x2200006dffff,[161323,94063]),
  (107,0x8033a77ff,[149693,112643,85067]),
  (109,0x26f7ff,[152491,136951]),
  (113,0x10000d2f7ff,[79943,49957]),
  (127,0x1215f57ff,[87037,63913]),
  (131,0x20c777ff,[62731,44111]),
  (137,0x48af7ff,[47407]),
  (139,0x40000425f7ff,[94999,38371]),
  (149,0x1000002c7fff,[118739,72341]),
  (151,0x2002030f7ff,[88399,45769])]
private def g3_37p2 : List Row := [(157,0x2402f7fd,[108907,82387]),
  (163,0x46e7ff,[32353,27277]),
  (167,0x2012f7ff,[104003,82723]),
  (173,0x8610b7ff,[50513]),
  (179,0x810277fd,[82249]),
  (181,0x282006b7fd,[]),
  (191,0x419b7ff,[89381,73981]),
  (193,0x11f7ff,[86267,75703]),
  (197,0x28046c7ff,[70027,61967]),
  (199,0x2b7ff,[83519,61531]),
  (211,0x4577ff,[84199,57809]),
  (223,0x400b7fd,[71913,68987])]
private def g3_37p3 : List Row := [(227,0x200043177f,[75377]),
  (229,0x2d7ff,[67349,52711]),
  (233,0x28405ff,[67387,61627]),
  (239,0x1e7ff,[57469,57139]),
  (241,0x8077fd,[73441]),
  (251,0x17fd,[69269,63841]),
  (257,0x1817f,[68573])]
private def g3_37 : List Row := g3_37p0 ++ g3_37p1 ++ g3_37p2 ++ g3_37p3
private def g3_41p0 : List Row := [(43,0x707d7cfff,[325921,310459,49849]),
  (47,0x110efafff,[95819,75949]),
  (53,0x802029f6fff,[122329,12959]),
  (59,0x157eefff,[223523,204517,105257,60217]),
  (61,0x35f1ffff,[198127,164573,24923]),
  (67,0x40000a59efff,[171571,137531]),
  (71,0x1832013afff,[188087,102943]),
  (73,0x1648befff,[151709,53569]),
  (79,0x4920944fff,[83267,8117]),
  (83,0x20225efff,[136639,93799]),
  (89,0x401604efff,[8837]),
  (97,0x2a8b4fff,[151891,131759])]
private def g3_41p1 : List Row := [(101,0x24e4efff,[79243,36203]),
  (103,0x81eefff,[128071,122219]),
  (107,0x187cfff,[119191,101081,53831]),
  (109,0xa4156fff,[111427,16363]),
  (113,0x1718fff,[137789,119849]),
  (127,0x400024cfff,[82609]),
  (131,0x4059cfff,[66877,44117]),
  (137,0x53afff,[75079,47191]),
  (139,0x3dcafff,[36473]),
  (149,0x410dcfff,[101383,88937,56723]),
  (151,0x10000001dcfff,[93473]),
  (157,0x4002104efff,[69061,51071,27919])]
private def g3_41p2 : List Row := [(163,0x206fff,[99401,88999]),
  (167,0x1900fff,[34319]),
  (173,0x415c7ff,[92501,42451]),
  (179,0x40b0fff,[]),
  (181,0xde7ff,[45307]),
  (191,0x3efff,[77837,40727]),
  (193,0x400094fff,[56359,42589]),
  (197,0x4048fff,[73189,64171]),
  (199,0xc54bff,[79357]),
  (211,0x88fff,[72577,63667]),
  (223,0xe7ff,[68311,67721]),
  (227,0x4000008bff,[64489])]
private def g3_41p3 : List Row := [(229,0x802fff,[63353,56213]),
  (233,0x100c3ff,[68681,62171]),
  (239,0x10000ffd,[62113,59333]),
  (241,0x4007ff,[63103]),
  (251,0x82bd,[63383])]
private def g3_41 : List Row := g3_41p0 ++ g3_41p1 ++ g3_41p2 ++ g3_41p3
private def g3_43p0 : List Row := [(47,0x808069f9fff,[210277]),
  (53,0x80021f7fff,[76033]),
  (59,0x20cce2dfff,[127549,115091]),
  (61,0x35addfff,[238949,235421,122711]),
  (67,0x11b62dfff,[225977,86327,25147]),
  (71,0xb5dfff,[214091,39059]),
  (73,0x400004bdfff,[45077,5783]),
  (79,0x296dfff,[128119,59461]),
  (83,0x323dfff,[111623]),
  (89,0x1020fcfff,[101159]),
  (97,0x10006dfff,[140177,53047]),
  (101,0x2001004b5fff,[79459,41311])]
private def g3_43p1 : List Row := [(103,0x675fff,[60713,28807]),
  (107,0x8286d7ff,[105563,27733]),
  (109,0x400575fff,[100651,36251]),
  (113,0x42dfff,[136447,15497]),
  (127,0x96d7ff,[119237,114113,102203]),
  (131,0x55dfff,[61751,22369]),
  (137,0x11219fff,[56873,49493]),
  (139,0x10000009ddfff,[81901,45179]),
  (149,0x4065fff,[66359,34429]),
  (151,0x41cfff,[53191,25759]),
  (157,0x10001dfff,[74383]),
  (163,0x50dc7fd,[95023])]
private def g3_43p2 : List Row := [(167,0x101fa4fff,[37087,30223]),
  (173,0x401d7ff,[84317]),
  (179,0xecfff,[73771,46511]),
  (181,0x40997ff,[60449,55091]),
  (191,0x800e9fff,[65789,46231]),
  (193,0xecdfd,[77747]),
  (197,0x45fff,[75967,46217]),
  (199,0x4a9fff,[57619,42641]),
  (211,0x414ffd,[70901,54599]),
  (223,0x887ff,[62987,59977]),
  (227,0x5fff,[57943,52973]),
  (229,0x10000002087ff,[64751,61609])]
private def g3_43p3 : List Row := [(233,0x44095fd,[60763]),
  (239,0x20000014ff,[63731]),
  (241,0x45ff,[63949,62941])]
private def g3_43 : List Row := g3_43p0 ++ g3_43p1 ++ g3_43p2 ++ g3_43p3
private def g3_47p0 : List Row := [(53,0x1084f3fff,[180793,113717,112417,105107,55673]),
  (59,0x1110040cebfff,[239249]),
  (61,0x40245c4bfff,[203461,127931,95441]),
  (67,0x408482bfff,[149353,61247,59263]),
  (71,0x10e13fff,[158341,122201,15089]),
  (73,0x10040047bfff,[84803,76697,43343]),
  (79,0x2000104133fff,[13561]),
  (83,0x10000217afff,[138337,55163,48907]),
  (89,0x20477bfff,[149621,23971]),
  (97,0x8700d3fff,[126517]),
  (101,0x833bfff,[106979,20681]),
  (103,0x4000205c2fff,[128477,67693])]
private def g3_47p1 : List Row := [(107,0x26bfff,[59833,17623]),
  (109,0x200009f3bff,[103349,64219]),
  (113,0x41063fff,[56977,13967]),
  (127,0x21423fff,[103007,82877]),
  (131,0x433afff,[90599,48761]),
  (137,0xb61fff,[40037,19007]),
  (139,0x373eff,[70621,32609]),
  (149,0x200052bffd,[94301,38999]),
  (151,0x101313efd,[85341]),
  (157,0x2001806aaff,[71147,69233]),
  (163,0x5a13fff,[76777,31963]),
  (167,0x800a2eff,[81233,62417])]
private def g3_47p2 : List Row := [(173,0x90c9dff,[67633]),
  (179,0x204affd,[37991]),
  (181,0x808823efd,[43259,33871]),
  (191,0x80bffd,[69379,67839]),
  (193,0x103fff,[61363,50857]),
  (197,0x52bff,[57457,51437]),
  (199,0x2003fff,[50861,47561]),
  (211,0x342aff,[56851,56071]),
  (223,0x41bff,[61487,59617]),
  (227,0x15327f,[60373,59167]),
  (229,0x207107f,[59419,56801]),
  (233,0x3aff,[54917])]
private def g3_47p3 : List Row := [(239,0x4001ff,[57821]),
  (241,0x243d,[58631])]
private def g3_47 : List Row := g3_47p0 ++ g3_47p1 ++ g3_47p2 ++ g3_47p3
private def g3_53p0 : List Row := [(59,0x884f67fff,[181409,129049]),
  (61,0x40a97fff,[141989,21121]),
  (67,0x600020b7ffd,[160243,95233,36847]),
  (71,0x4100173fff,[34471]),
  (73,0x2048477ff,[123313,89797,83323]),
  (79,0x1c37fff,[122219,31139]),
  (83,0x2272fff,[41017]),
  (89,0x100000016ffff,[140939,139651,15619]),
  (97,0x73fff,[128237,62707]),
  (101,0x177ffd,[124349,38509]),
  (103,0x900073fff,[51377,18587]),
  (107,0x80100025fff,[66713,53717])]
private def g3_53p1 : List Row := [(109,0x217fff,[42881,30539]),
  (113,0x13977ff,[30967,26417]),
  (127,0x800127ffd,[26283]),
  (131,0x10f3fff,[38789,32341]),
  (137,0x123ffd,[89603,29567]),
  (139,0x183fff,[86111,81181,39209,39139]),
  (149,0x4e3ffd,[69821,63299]),
  (151,0x90085dff,[40129,22951]),
  (157,0x400100442fff,[53327,29633]),
  (163,0x40000007fff,[77153,27653]),
  (167,0x1000477ff,[58963]),
  (173,0x800917ff,[70183,44773])]
private def g3_53p2 : List Row := [(179,0x1101dff,[42181]),
  (181,0x13fdf,[57191]),
  (191,0x4242dfd,[65621,45289]),
  (193,0x101fff,[55313,40087]),
  (197,0x8073ff,[56633,42307]),
  (199,0x10ffd,[52081,46279]),
  (211,0x20bfd,[59401,45699]),
  (223,0x27fd,[52103,50243]),
  (227,0x9ff,[54503]),
  (229,0x2ff,[53279])]
private def g3_53 : List Row := g3_53p0 ++ g3_53p1 ++ g3_53p2
private def g3_59p0 : List Row := [(61,0x8086cf9ff,[153473,71207]),
  (67,0x100a980ffff,[36299,15149]),
  (71,0x444bfff,[150413,134507,108187]),
  (73,0x21000ef7ff,[106991,55961]),
  (79,0x44a1704ffff,[138527,30977]),
  (83,0x1086fbff,[134291,132499,10981]),
  (89,0x56ffff,[108107,46933]),
  (97,0xe3fff,[63439,42979]),
  (101,0x818a87dff,[103577,65033,62957,27107]),
  (103,0x11107fff,[93491,43669]),
  (107,0x26bfff,[34819]),
  (109,0x84586fff,[90913,39887])]
private def g3_59p1 : List Row := [(113,0x96275ff,[43661,38959]),
  (127,0x400022f5ff,[75931]),
  (131,0x527fff,[82003,71377]),
  (137,0x34081145fff,[43159,37619]),
  (139,0x14fdff,[42157,19493]),
  (149,0x404b5ff,[52823,31417]),
  (151,0x4fdfd,[41343,40847]),
  (157,0x4efff,[70831,40169]),
  (163,0x4000106ffd,[35331,33569]),
  (167,0x2000010adff,[47501]),
  (173,0x70ddff,[52541,42089]),
  (179,0x11839fd,[58277,37263])]
private def g3_59p2 : List Row := [(181,0x2fffd,[53357,51343]),
  (191,0x103004fff,[46103]),
  (193,0x2287fd,[54679,37899]),
  (197,0x80000079fd,[45061,44339]),
  (199,0x44ffd,[46373,43713]),
  (211,0x209fd,[50997]),
  (223,0x80fd,[50489])]
private def g3_59 : List Row := g3_59p0 ++ g3_59p1 ++ g3_59p2
private def g3_61p0 : List Row := [(67,0x8024a1fffd,[142759,124919,78409,48899]),
  (71,0x15c1ffff,[92467,71537]),
  (73,0x102d04e3ff,[104089,58651]),
  (79,0x18defff,[123503,43733,37307]),
  (83,0x161ccbff,[50221,30271]),
  (89,0x81400dfff,[92657,21143]),
  (97,0x200896bfff,[96211,49801]),
  (101,0x1015cdffd,[59023,53863]),
  (103,0x200830fdfd,[48541,43151]),
  (107,0x8200415fff,[93419,77281,17749]),
  (109,0x80024260abff,[94063]),
  (113,0xd877ff,[36089])]
private def g3_61p1 : List Row := [(127,0x200000100fbff,[79829,78751]),
  (131,0x42493fff,[39023,28573]),
  (137,0x84487ffd,[75821,29989]),
  (139,0x61ebff,[63103,36643]),
  (149,0x20010d3ff,[42697,32533]),
  (151,0x8020bbff,[62827,57793]),
  (157,0x48007bff,[38009]),
  (163,0x643bfd,[48381,42989]),
  (167,0xafff,[65089,57791]),
  (173,0x414d7ff,[53569,33809]),
  (179,0x7fff,[48073,42233]),
  (181,0x200cbff,[53707])]
private def g3_61p2 : List Row := [(191,0x2483ff,[57157,44053]),
  (193,0x40d1ff,[50159]),
  (197,0x174ff,[50299,40189]),
  (199,0x80a3ff,[44357,43553]),
  (211,0x840041fd,[50023,47693])]
private def g3_61 : List Row := g3_61p0 ++ g3_61p1 ++ g3_61p2
private def g3_67p0 : List Row := [(71,0x80000547ffff,[79691,43991]),
  (73,0x30022f7ff,[98827]),
  (79,0x50000403ffff,[52561,6499]),
  (83,0x4009a7bff,[103723,66427]),
  (89,0x100002324fff,[62609,13001]),
  (97,0x200216fff,[27143]),
  (101,0x40040111dfbd,[73679,24201]),
  (103,0x2000201ffbf,[93073,72223,20897]),
  (107,0x835fff,[73547,28867]),
  (109,0x217fff,[70951,12659]),
  (113,0x24040ffff,[61717]),
  (127,0x1029d7ff,[53857])]
private def g3_67p1 : List Row := [(131,0x11419fff,[31189]),
  (137,0x8015fbf,[59617,33127]),
  (139,0x81bffd,[52319,27259]),
  (149,0x1000f7ff,[62219,51791]),
  (151,0x20ffff,[59401,43811]),
  (157,0xcfff,[26903]),
  (163,0x80123bff,[53063,40127]),
  (167,0x1cfff,[54233,53377]),
  (173,0x22fdff,[54377,51907]),
  (179,0x6ffd,[46339]),
  (181,0x3bff,[49939]),
  (191,0x1103ff,[48289,46639])]
private def g3_67p2 : List Row := [(193,0x26dbd,[46927,44903]),
  (197,0x99ff,[46297,43627]),
  (199,0x8002092fd,[44739,44501]),
  (211,0x9fd,[45281,44819])]
private def g3_67 : List Row := g3_67p0 ++ g3_67p1 ++ g3_67p2
private def g3_71p0 : List Row := [(73,0x840128177ff,[51671,36661]),
  (79,0x5c63fff,[92987]),
  (83,0x1001ffff,[10921]),
  (89,0x30115fff,[77347,64093]),
  (97,0x20004041bffd,[46309,30949]),
  (101,0x1027fff,[68203,38173]),
  (103,0x80008b73fff,[62519,31621]),
  (107,0x157fff,[53549]),
  (109,0x20837bff,[21943,21433]),
  (113,0x40023ffff,[69779,34691,28619]),
  (127,0x200177ff,[18731]),
  (131,0x2014fff,[67783])]
private def g3_71p1 : List Row := [(137,0x1efff,[46609,39101]),
  (139,0x1000018317fd,[28477]),
  (149,0x2037ff,[41453]),
  (151,0x8026fff,[33487]),
  (157,0x102fff,[31819]),
  (163,0x266ff,[33151,31951]),
  (167,0x12097fd,[53491,49911]),
  (173,0x52195ff,[46561]),
  (179,0x67ff,[33767,32507]),
  (181,0x10000037ff,[42127,35813]),
  (191,0x100007ff,[47627,45583]),
  (193,0x2019fd,[46231,39339])]
private def g3_71p2 : List Row := [(197,0x156fd,[46049,43371]),
  (199,0x40000a1fd,[39827])]
private def g3_71 : List Row := g3_71p0 ++ g3_71p1 ++ g3_71p2
private def g3_73p0 : List Row := [(79,0x4b7fff,[25621,14449]),
  (83,0x226f3ff,[62053,17177]),
  (89,0x822f7ff,[25919,16019]),
  (97,0x100000006d7ff,[91237]),
  (101,0x20000802ffff,[66701,37061]),
  (103,0x808bf7ff,[60413,42157,36853]),
  (107,0x4047fff,[81803,25057]),
  (109,0xc747ff,[78311,77359,64451]),
  (113,0x43fbff,[70933,45593,24523]),
  (127,0x241d3ff,[16937]),
  (131,0x10002fdff,[22391]),
  (137,0x2000400677fd,[65783,20227])]
private def g3_73p1 : List Row := [(139,0x680bbff,[29581]),
  (149,0x141f5fd,[42319,30059]),
  (151,0x2c55ff,[42701,25561]),
  (157,0x8001fff,[44257,30607]),
  (163,0x4c7ff,[46817,40847]),
  (167,0x2a5fd,[40673,28643]),
  (173,0x1000022dff,[36847,31687]),
  (179,0x200000037ff,[42421,34651]),
  (181,0x3177d,[47689,36161]),
  (191,0x800a37f,[42541]),
  (193,0x817ff,[44417]),
  (197,0x603ff,[43793,42407])]
private def g3_73p2 : List Row := [(199,0x87fd,[43609,41121])]
private def g3_73 : List Row := g3_73p0 ++ g3_73p1 ++ g3_73p2
private def g3_79p0 : List Row := [(83,0x100022fff,[8201]),
  (89,0x880085fff,[72923]),
  (97,0x16bffd,[57731,24971]),
  (101,0x1087fff,[71023,50093,40387]),
  (103,0x337bfff,[39911,38119,17161]),
  (107,0x8000100dfff,[38419]),
  (109,0x22406fff,[24097,22937]),
  (113,0x400a7fff,[55331,29329]),
  (127,0x1415fff,[62191]),
  (131,0x10dfff,[41227]),
  (137,0x1000000047fff,[39931]),
  (139,0x88bfff,[32887])]
private def g3_79p1 : List Row := [(149,0x8a7ff,[33547,28927]),
  (151,0x801efff,[49363,43973]),
  (157,0x106bfd,[39131,38791]),
  (163,0x2004227ff,[50231,31531]),
  (167,0x22fbf,[50299,46481]),
  (173,0x100024fff,[32621]),
  (179,0x40cdfd,[35227,34453]),
  (181,0x1000000927fd,[]),
  (191,0x40bfd,[41317]),
  (193,0xbfd,[]),
  (197,0x40006ff,[40169]),
  (199,0x97f,[42277,41617])]
private def g3_79 : List Row := g3_79p0 ++ g3_79p1
private def g3_83p0 : List Row := [(89,0x409ffff,[60031,30211]),
  (97,0x9e7fd,[63033,62417]),
  (101,0x297ffd,[43441,15319,13681]),
  (103,0x203dfff,[60637,51407]),
  (107,0x757fd,[37837,17243]),
  (109,0x408abff,[58321,54779]),
  (113,0x200000006ffff,[62693,14683]),
  (127,0x200a4bff,[56737]),
  (131,0x100000104fff,[30841]),
  (137,0x64fff,[41057,25237]),
  (139,0x4066fff,[54841,48341]),
  (149,0x100947fd,[50129,42071])]
private def g3_83p1 : List Row := [(151,0x28004bff,[23711]),
  (157,0x11fff,[]),
  (163,0x4000fff,[48827]),
  (167,0x237fd,[45317,42017]),
  (173,0xb05ff,[46273]),
  (179,0x43fd,[35011,34101]),
  (181,0x17ff,[38839]),
  (191,0xb7f,[41309]),
  (193,0x17ff,[41003,40433]),
  (197,0x77c,[40387]),
  (199,0x87d,[40151,39681])]
private def g3_83 : List Row := g3_83p0 ++ g3_83p1
private def g3_89p0 : List Row := [(97,0x220093ffd,[24001,21661]),
  (101,0x366fff,[67763,19507]),
  (103,0x800000a6fff,[67931]),
  (107,0x102005fff,[18439]),
  (109,0x20b5fff,[57457,47623]),
  (113,0x4020000bf7f,[38551,15919]),
  (127,0x4190ffd,[57689]),
  (131,0x2001021fff,[44273]),
  (137,0x800cfff,[37319]),
  (139,0x2cfff,[23873]),
  (149,0x100237ff,[43943]),
  (151,0x400028db7f,[39337,30853])]
private def g3_89p1 : List Row := [(157,0x80008ffd,[44701]),
  (163,0x4fff,[30059,28261]),
  (167,0x5dff,[33071,32191]),
  (173,0x100004dfd,[32651,30119]),
  (179,0x47ff,[]),
  (181,0x800002e7f,[39707,38023]),
  (191,0x19fd,[36563]),
  (193,0x4057d,[37431])]
private def g3_89 : List Row := g3_89p0 ++ g3_89p1
private def g3_97p0 : List Row := [(101,0x9fbff,[49549,44159]),
  (103,0x400000187ffd,[13697]),
  (107,0x239ffd,[61583,32377]),
  (109,0xa6fff,[26569,22801]),
  (113,0x10003fff,[48017,32687]),
  (127,0x40400000cbff,[40177]),
  (131,0x823dfd,[47689,24121]),
  (137,0x2203fff,[47233,36247]),
  (139,0x921efd,[40731,38569]),
  (149,0x8b77d,[30391]),
  (151,0x28c7ff,[33751]),
  (157,0x20427fd,[35353])]
private def g3_97p1 : List Row := [(163,0xbff,[30703]),
  (167,0xdfd,[38237,28887]),
  (173,0x27fd,[33533,32077]),
  (179,0x61fd,[33769,33259]),
  (181,0x134df,[37721])]
private def g3_97 : List Row := g3_97p0 ++ g3_97p1
private def g3_101p0 : List Row := [(103,0x400045efbf,[32861]),
  (107,0x40007ffd,[44171,13199]),
  (109,0xc1006ffd,[36913,30543]),
  (113,0x8000026fff,[39979,28081]),
  (127,0x400a16f7d,[22871]),
  (131,0x800000ff7f,[29587]),
  (137,0x217fbd,[44179,37669]),
  (139,0x22bfff,[30637,27947]),
  (149,0x80317fd,[25747]),
  (151,0x198d7f,[38543,32183]),
  (157,0x9dff,[36529,34681,33199]),
  (163,0x80102bfd,[27129])]
private def g3_101p1 : List Row := [(167,0xafbd,[30399]),
  (173,0xcd7d,[32009,31099]),
  (179,0x100000137f,[34087]),
  (181,0x105ff,[34453])]
private def g3_101 : List Row := g3_101p0 ++ g3_101p1
private def g3_103p0 : List Row := [(107,0x217ffd,[39103]),
  (109,0x602fff,[54541,28631]),
  (113,0x3efff,[25013,18047]),
  (127,0x16bff,[30473,27283,24907]),
  (131,0x2200d7ff,[18451]),
  (137,0x834fbf,[24767,19597]),
  (139,0x100000001debf,[39191,35941]),
  (149,0x8a407ff,[25349]),
  (151,0x3bfd,[37409,30101]),
  (157,0x817fd,[33073,25717]),
  (163,0x62efd,[28247]),
  (167,0x127fd,[37777,30607])]
private def g3_103p1 : List Row := [(173,0x2069ff,[34453,34277]),
  (179,0x2bfd,[35669,34451]),
  (181,0xf9f,[34319,33799])]
private def g3_103 : List Row := g3_103p0 ++ g3_103p1
private def g3_107p0 : List Row := [(109,0x411fff,[29581]),
  (113,0x436bff,[35993,13303]),
  (127,0x123bfd,[39443,33827]),
  (131,0x205dff,[23711]),
  (137,0x814fff,[45013,22973]),
  (139,0x20005fff,[41549,33149]),
  (149,0x100247fd,[40389]),
  (151,0x317ff,[35251,31699]),
  (157,0xb3fd,[37423,34343]),
  (163,0x100bff,[36083]),
  (167,0x10006fe,[33217,30808]),
  (173,0x4afd,[32757,30993])]
private def g3_107p1 : List Row := [(179,0x42fd,[33361,32059]),
  (181,0x800fe,[33251,32894])]
private def g3_107 : List Row := g3_107p0 ++ g3_107p1
private def g3_109p0 : List Row := [(113,0x77fd,[21741,15321]),
  (127,0x1001fff,[44579,34691]),
  (131,0x48fff,[38677,20857]),
  (137,0x28036ff,[23981,18899]),
  (139,0xa09eff,[37993,30643]),
  (149,0x24433fd,[28453]),
  (151,0xafff,[39107,31547]),
  (157,0x40003bfd,[35809]),
  (163,0x800024007fd,[37229]),
  (167,0x20efd,[34701,32309]),
  (173,0x7fd,[34491]),
  (179,0x1fd,[32583,32297])]
private def g3_109p1 : List Row := [(181,0x10dd,[33707,33023])]
private def g3_109 : List Row := g3_109p0 ++ g3_109p1
private def g3_113 : List Row := [(127,0x8dfff,[35803,31223]),
  (131,0x402bf7f,[40639,34189]),
  (137,0x1a0fff,[39343,33857]),
  (139,0x804beff,[36061]),
  (149,0x6f7f,[39241,34079]),
  (151,0x177fd,[32651,22991]),
  (157,0x1003ff,[36247,33667]),
  (163,0x97fd,[]),
  (167,0xa4ff,[28813]),
  (173,0x10000000405bd,[]),
  (179,0x2013d,[32941,32161])]
private def g3_127 : List Row := [(131,0x21fff,[28421,18229]),
  (137,0x120fff,[37273]),
  (139,0x7efd,[]),
  (149,0x100057fd,[]),
  (151,0x2a0bff,[33941]),
  (157,0x280bfd,[31417,27743]),
  (163,0xeff,[27163]),
  (167,0x3ff,[]),
  (173,0x805d,[30333,30293])]
private def g3_131 : List Row := [(137,0xa27ff,[25799]),
  (139,0x101aff,[28817,28313]),
  (149,0x97ff,[28387]),
  (151,0x314ff,[33623,23437]),
  (157,0x207ff,[25609]),
  (163,0x68fd,[28099,27371]),
  (167,0x201df,[29389])]
private def g3_137 : List Row := [(139,0x28fff,[27371,23431]),
  (149,0x8a7fd,[30341,29571]),
  (151,0xe6ff,[23131]),
  (157,0xaafd,[29717,26567]),
  (163,0x2fd,[27257,27067]),
  (167,0x2fd,[28627,28337])]
private def g3_139 : List Row := [(149,0x41907fd,[25537]),
  (151,0x2967f,[27007,23993]),
  (157,0x1bfd,[28999]),
  (163,0x28fd,[28879]),
  (167,0x40bd,[28489,28199])]
private def g3_149 : List Row := [(151,0x10157d,[26127,25583]),
  (157,0x12fd,[27899,27119]),
  (163,0x47d,[27109])]
private def g3_151 : List Row := [(157,0x1ff,[27311]),
  (163,0x17c,[27054])]
private def g5_7p0 : List Row := [(11,0x39fefffffffef,[5173727,5113193,5056421,4837337,4832501,4575257,4495907,4182293,4022861,3828911,3778853,3672563,3331421,2466449,2444021,2206157,2025707,1386647,986849,716099,678353,435077,115667,98183,8159,5759]),
  (13,0x37effdffffff,[4327003,3624763,3577213,3415297,3208651,2995009,2852869,2611309,2482471,2272639,2146663,2105377,2035417,1963903,1849249,1284667,1199899,975097,624109]),
  (17,0x173f5dfffffff,[3100943,3005591,2794193,2708339,2423669,2404211,2244293,1910717,1660247,1637297,1216661,944693,444443]),
  (19,0x206fbffffffff,[2943793,2798479,2751283,2014069,1960879,1385863,1338829,1041289,860683,782437,763531,532309,491233,210559,140863,5029]),
  (23,0x81dfffffffff,[2315069,2230409,2021933,1990283,1650191,1092173,980171,202877,50339]),
  (29,0x12bafffffdff,[1944461,1688387,1307591,935633,923183,504599,493247]),
  (31,0x298813ddffff7,[1776637,1480477,967921,452281,236281,14653]),
  (37,0x11079affffff7,[1343659,1116637,984553,909577,743581,643261,270961]),
  (41,0x20033edffeff7,[1292519,1281821,297563,226211,71147,39863]),
  (43,0x611b7ffdff7,[1142371,714793,697771,347959]),
  (47,0x144099fffbfff,[1179557,797141,784349,561023,388733,282341,209939]),
  (53,0x84b667ff7ff7,[931199,463901,402011,316853,184649])]
private def g5_7p1 : List Row := [(59,0x666ffeffff,[502517,487463,471167,308111,89681]),
  (61,0x260bebdffff,[828109,715909,536689,479749,449257,271189,120793]),
  (67,0x800973bbffff,[601621,434479,241057,237733,169657]),
  (71,0x104048fd7fff7,[614021,278699,250361,132137]),
  (73,0x795eff7ff,[319327,264739,51409]),
  (79,0xc7ccffffb,[646291,600181,218737,26263]),
  (83,0x2000076bffff7,[379451,360329]),
  (89,0x102347fffff,[470039,395597,347609,115373]),
  (97,0xe6fffff3,[560701,489439,151339]),
  (101,0xc02268dfffff,[499043,242129,175361,127331]),
  (103,0x210efffff,[248869,16459]),
  (107,0x8004777fff,[417161,375311,316499,264827,225917])]
private def g5_7p2 : List Row := [(109,0x402203dbfffb,[260773,253879]),
  (113,0x600c7bffff,[501491,90731]),
  (127,0x8188eaffff7,[447409,278671,253579]),
  (131,0x20804487afff7,[434873,355559,174983]),
  (137,0x8803ffffff,[352463,181787,68687]),
  (139,0x8c10012ffff7,[286633,34297]),
  (149,0xad7df7f7,[373859,284369,161267]),
  (151,0x2002ffffff,[158923,94789,30271]),
  (157,0x1c71ffff7,[325051,290911]),
  (163,0x17ff7ff,[225217,156817]),
  (167,0x458dfff3,[277727,88589]),
  (173,0x101093fdff3,[277703,203033,65027,64853])]
private def g5_7p3 : List Row := [(179,0x99edfff7,[189731,120431,77141]),
  (181,0x76f7ff7,[172327,82267,70537]),
  (191,0x84062dfffb,[228713,185663,99683]),
  (193,0x18d7fffb,[290971,161839]),
  (197,0x449f7ff7,[252029,137477,110723]),
  (199,0x588121fff7,[247867,242917,236083,59929]),
  (211,0x20002bbffff,[235483,127399]),
  (223,0x800a0b7f7fb,[248263,82141]),
  (227,0xbfffff,[228533,193289]),
  (229,0x144973fff3,[154507,68113]),
  (233,0x108cbfff3,[243227,151139,150323]),
  (239,0x10025dfff3,[155033,102317])]
private def g5_7p4 : List Row := [(241,0x40000bbdff3,[202639,132241]),
  (251,0x234fff3,[149561,143009]),
  (257,0x10001012ffff7,[128021,113051]),
  (263,0x5249edfff,[131381,82937]),
  (269,0x402fff3,[138473,111461]),
  (271,0x1819ffff,[111217,110563,108217]),
  (277,0xc43fff7,[189433]),
  (281,0x8010003fbff7,[158927,137873]),
  (283,0x1086bff7,[194479,183421]),
  (293,0x1b17ff3,[188459,186977]),
  (307,0x435dff7,[170029,95233]),
  (311,0x200000458fffb,[154727,141431])]
private def g5_7p5 : List Row := [(313,0x40167ff3,[143311,115171]),
  (317,0x10c1bfff,[129209,128903]),
  (331,0x2ddff7,[127051,113587]),
  (337,0x326ff3,[115099]),
  (347,0x62fdf3,[131837,122069]),
  (349,0xeaff7,[163129,138547]),
  (353,0x53df7,[147623,128243]),
  (359,0x807ff3,[153743]),
  (367,0x286efb,[144589,141541]),
  (373,0x677f3,[152767,141613]),
  (379,0x5df3,[150715]),
  (383,0xa3b3,[146843])]
private def g5_7 : List Row := g5_7p0 ++ g5_7p1 ++ g5_7p2 ++ g5_7p3 ++ g5_7p4 ++ g5_7p5
private def g5_11p0 : List Row := [(13,0x1b1ff9fffffff,[2787773,2681417,2363981,1856003,1636247,1487663,1221263,1167209,945653,918143,444077,427487,149321]),
  (17,0x22ecbdfffffef,[1774327,1683553,1484701,1395811,871399,392863,333103,326713,263719,247927]),
  (19,0x168a7ffffffff,[1680491,1487999,1440077,1333859,1062293,1048247,550181]),
  (23,0x8e5b7ffffef,[1536757,1535533,1157131,715543,648007,294493,252199,83173]),
  (29,0xa85ffeffdef,[1154971,1105849,285613]),
  (31,0x40830bffffef,[849647,677471,592811,357053,151859]),
  (37,0x1018df7fff7ef,[650999,643781,375653,351473,157463]),
  (41,0x447fffefef,[848437,705373,566521,423109,131503]),
  (43,0x18194fdedfff,[736433,652601,577043]),
  (47,0x1029dbffbfff,[690397,672823,666661,644737,430021,329149,204367]),
  (53,0x1085073db7fef,[487009,407833,385213,203059]),
  (59,0x80687effff,[561607,495727,208891,199543,195631,180601,87271,34483])]
private def g5_11p1 : List Row := [(61,0x5cbddffef,[200183,198221,175211,84743]),
  (67,0x200003eebffff,[466451,459101,243743,90599]),
  (71,0x2c153c75ffef,[450691,18871]),
  (73,0x81811afffef,[254363,167633]),
  (79,0x34c9cfffef,[329507,308909,237137,61493]),
  (83,0x884bfffef,[435037]),
  (89,0x416bffff,[399163,322249,262543]),
  (97,0x108c7bffef,[166667]),
  (101,0x2000197fffef,[129403,65419]),
  (103,0x2125fffff,[280361,188633,16493]),
  (107,0x4343a3dfef,[179269,170161]),
  (109,0x110845457fef,[317687,280703,271169,151247])]
private def g5_11p2 : List Row := [(113,0x13018ddffef,[229423,213589,80239]),
  (127,0x3221d9dfef,[237221]),
  (131,0x4efffef,[253003,83197,42487]),
  (137,0x20f7ffeb,[196033,163915]),
  (139,0x100896bffef,[156521,57383]),
  (149,0x80820effff,[110563,69457]),
  (151,0x800001f2ffef,[124001,89057]),
  (157,0x3f7fef,[72563,58283]),
  (163,0x24cfffef,[100523,58229,52709]),
  (167,0x2031fffb,[160309,159541]),
  (173,0x8008024b7fef,[85801,77431]),
  (179,0x4040200cffff,[131101,123289])]
private def g5_11p3 : List Row := [(181,0x14cffeb,[168743,148901]),
  (191,0x4a67fef,[80653,48541]),
  (193,0x1747fef,[87401,74639]),
  (197,0xc06ffef,[129709,41359]),
  (199,0x10002e6dfef,[176201,155219]),
  (211,0x577ffef,[171443,125753]),
  (223,0x250b7feb,[158621]),
  (227,0x20200014fffb,[146323,73483]),
  (229,0x47feef,[72389,57059]),
  (233,0x113d3feb,[142141,128467]),
  (239,0x40041895fef,[131773]),
  (241,0x800affeb,[111689,85733])]
private def g5_11p4 : List Row := [(251,0x407bfef,[109537,106831]),
  (257,0x4004004b6feb,[120961]),
  (263,0x10000122bfeb,[106279,101449]),
  (269,0x200000808ffeb,[85849]),
  (271,0x40000014ffeb,[106247,97883]),
  (277,0x217b7ef,[120539,107897]),
  (281,0x40cf7ef,[122029,100939]),
  (283,0x118f7ef,[89027]),
  (293,0x4fbeb,[112975,92983]),
  (307,0x40842feb,[111395]),
  (311,0xa37eb,[116197,105673]),
  (313,0x20000033ffb,[111329,106877])]
private def g5_11p5 : List Row := [(317,0x20012feb,[114343,110311]),
  (331,0x16b,[109793])]
private def g5_11 : List Row := g5_11p0 ++ g5_11p1 ++ g5_11p2 ++ g5_11p3 ++ g5_11p4 ++ g5_11p5
private def g5_13p0 : List Row := [(17,0x15df2fdffffbf,[1175033,814439,224243]),
  (19,0xa07bf9ffff5f,[1532467,1466197,1438267,1138387,573751,361093,356641,96241]),
  (23,0x511bb5fffedf,[1062527,731669,318047,248669,103217]),
  (29,0x262017ffffddf,[1052669,971387,848201,777893,761903,742991,118553]),
  (31,0xb2ffdfbdf,[748159,739303,422239,278353,228409]),
  (37,0x43365ffdf7df,[720217,430039,266113,233347]),
  (41,0x5392abfefdf,[664331,597071]),
  (43,0x1461ffdfff,[605593,385711]),
  (47,0x902172ffbfff,[267221,154097,31883]),
  (53,0x2040417f7fff,[579947,217211]),
  (59,0x40120abeffdf,[419807,389819,206639,44147]),
  (61,0x351649dffff,[369067,292003,134221,67003])]
private def g5_13p1 : List Row := [(67,0x2000014bbffdf,[266743,192193]),
  (71,0x101b07ffdf,[336869,129347,9629]),
  (73,0x14098fffdf,[419803,368227]),
  (79,0x20114ffffb,[305971,235897]),
  (83,0x40418b9ffdf,[268817,171239,128399]),
  (89,0x4000027dbfdf,[318911,8039]),
  (97,0x2ad77fdf,[299347,213211,150547]),
  (101,0x4abffff,[94811,40031]),
  (103,0x10001037ffdf,[247603,147643]),
  (107,0x4000064fffdf,[181367,102197]),
  (109,0xcfdffdf,[212983,194707,141913]),
  (113,0x40814a6ffdf,[250889])]
private def g5_13p2 : List Row := [(127,0x91fffdb,[203821,151267]),
  (131,0x10df7efdb,[151493,56531]),
  (137,0x6b2dffdb,[142349,106943]),
  (139,0x8018b37fdb,[104851,45757,43441]),
  (149,0x156affdf,[140939,125561]),
  (151,0x70b7fff,[175771,88657]),
  (157,0x540137fdb,[172297,163519]),
  (163,0x20414c37fdb,[166945,45259]),
  (167,0x100b1ffdf,[79889]),
  (173,0x100000039dfdb,[164771,136979,63311,34403]),
  (179,0x2a0b7fdf,[105653,77291]),
  (181,0x1002bdfdf,[124939,113623])]
private def g5_13p3 : List Row := [(191,0x21c22dfdf,[151979]),
  (193,0x44fbfdb,[139057,75763,57331]),
  (197,0x2201affdb,[85751]),
  (199,0x1035bfdf,[139369,59251]),
  (211,0x567fdf,[139801,66901]),
  (223,0x2418ffdf,[104347,61099]),
  (227,0x84000025bfdf,[93761,75407]),
  (229,0xfdfdb,[125359,92119]),
  (233,0x813bffb,[57353,57131]),
  (239,0x2101ffdb,[113681,77417]),
  (241,0x408035fff,[121747]),
  (251,0x84ffdb,[83117,78167])]
private def g5_13p4 : List Row := [(257,0x8011fdf,[104039,90473]),
  (263,0x14801bfdf,[111539,103973,93059]),
  (269,0x605fdf,[107231,104879]),
  (271,0x511fdb,[96841,86869]),
  (277,0x2024bfdb,[96223]),
  (281,0x3c37db,[99437,84743]),
  (283,0x40b7db,[103969]),
  (293,0x11fdb,[92165,90053]),
  (307,0x8043db,[99601,98677]),
  (311,0x1006db,[98759]),
  (313,0x40025a,[97978])]
private def g5_13 : List Row := g5_13p0 ++ g5_13p1 ++ g5_13p2 ++ g5_13p3 ++ g5_13p4
private def g5_17p0 : List Row := [(19,0x2168f7ffffbf,[1206761,1109741,1105103,1030223,687881,593687,508829,225683,160859,88997]),
  (23,0x207fb9bffffbf,[979477,752299,606013,467149,437977,280477]),
  (29,0x2ad3ffffdbb,[735247,722443,605431,381721,255301,111421]),
  (31,0x5437bffbbf,[738401,274739]),
  (37,0x2e73dff7bf,[577721,505649,393149,338627,298307,143537]),
  (41,0x256b73efbf,[417199,281893]),
  (43,0x10fedfffbf,[458963,299681,262217,244367]),
  (47,0x202e1ffaffbf,[491371,479209,420313,407707,121603,40351]),
  (53,0x120b203f7fbf,[376069,259807,147337,99793]),
  (59,0x902035bcffff,[255421,242311]),
  (61,0x1724bdffbf,[354647,241793,65141]),
  (67,0x10003aabdfbf,[341273,304721])]
private def g5_17p1 : List Row := [(71,0xa0677ffbb,[307519,283501,170041,148201]),
  (73,0x80106e7dfff,[290729,274049]),
  (79,0x3b82ffbf,[128669,128069,78509]),
  (83,0x5afefbb,[264403]),
  (89,0x806a04e7fbf,[196993,122209,19501]),
  (97,0x101fffbf,[214457,201899]),
  (101,0x8000211bffbf,[171673,21523]),
  (103,0x5fdfbf,[203153,68633]),
  (107,0x8075ffbf,[204859,59221]),
  (109,0xa2a7ffbf,[177557]),
  (113,0x800810377fbf,[147907,51241]),
  (127,0xc1d5fbf,[82583])]
private def g5_17p2 : List Row := [(131,0x10000549ff7bf,[111079,92683]),
  (137,0x8067f7bf,[163003,56827]),
  (139,0x1a73ffbb,[85571,63377]),
  (149,0x800147f7bb,[156283,107839]),
  (151,0x500017ffbf,[136061,80357]),
  (157,0x8000001dffbb,[126839,98321]),
  (163,0x400000fbfbf,[141761,138737,109433]),
  (167,0x17dfbf,[133363,128917,106531]),
  (173,0x204000807ddfb,[62977,32779]),
  (179,0x100913bfbb,[44059]),
  (181,0x9eefbb,[102227,44939]),
  (191,0x748b7dbb,[87277])]
private def g5_17p3 : List Row := [(193,0x2c35fbf,[100283,94019]),
  (197,0x20089ffbf,[47527]),
  (199,0x1100cffbb,[107453,103487]),
  (211,0x200317fbb,[86171,50915]),
  (223,0x2431fbf,[80447,52121]),
  (227,0x11807ffb,[60961,59023]),
  (229,0xa04bfbb,[72383,60017]),
  (233,0x10053cfbb,[76435,57283]),
  (239,0x1000004f7bb,[82573]),
  (241,0x63dfbb,[88661,83639]),
  (251,0x77fbb,[87223,70657]),
  (257,0x415fbb,[89563,83341])]
private def g5_17p4 : List Row := [(263,0x85fbf,[84739,78877]),
  (269,0x8fbf,[80191,72889]),
  (271,0x5000487bb,[75269]),
  (277,0x4001fbb,[78047]),
  (281,0x1a3bb,[82429,79459]),
  (283,0x20045bb,[80933])]
private def g5_17 : List Row := g5_17p0 ++ g5_17p1 ++ g5_17p2 ++ g5_17p3 ++ g5_17p4
private def g5_19p0 : List Row := [(23,0x22cdfffffff,[810209,768947,746771,683939,572027,394403,320681,114713,91589]),
  (29,0x1083b13fffdff,[427697,196037,77723]),
  (31,0x40033ffdffff,[588229,493057,387589,151651,53527]),
  (37,0x277fff77f,[566707,505591,353299]),
  (41,0x200005bffef7f,[285941,85091]),
  (43,0x1009a9bfdfff,[324529,227917]),
  (47,0x4a57fbf7f,[396779,367541,110771,43223]),
  (53,0x5000042f7fff,[151727,102257]),
  (59,0x43c25eff7f,[346751,327827,222311]),
  (61,0x12b3e5ff7f,[73477,60343,49033,21493]),
  (67,0x8159bdf7f,[284299,271693,264961,141331]),
  (71,0x8004047ff7f,[266333,247787])]
private def g5_19p1 : List Row := [(73,0x4285c4ff7b,[197203,68911]),
  (79,0x1095f377f,[184753,119653]),
  (83,0x25bfff7b,[169067,91577]),
  (89,0x865fbf7f,[188849,175937,170987]),
  (97,0x200010013ff7f,[205159,39163,26557]),
  (101,0x80130b3fffb,[87083,78623]),
  (103,0x80089fff7f,[199783,182341]),
  (107,0x80c00eb3f7b,[152819,104477]),
  (109,0x2295ff7b,[153199,29983]),
  (113,0x410733f7f,[60083,24509]),
  (127,0xd37df7b,[117937,56053]),
  (131,0x1004007df7f,[152897,105509,75521])]
private def g5_19p2 : List Row := [(137,0x141eff7b,[152783,127913]),
  (139,0x12bbf7f,[93337,78517]),
  (149,0x2218ffff,[83129,55343]),
  (151,0x10000001f6f7b,[51409]),
  (157,0x8000a0d7f7f,[90271,68953]),
  (163,0x1011dff7b,[125119,113899]),
  (167,0x82839f7f,[116189,31583]),
  (173,0x2844417f7b,[120095,97943]),
  (179,0x40000840df7f,[43541]),
  (181,0x8000405d77b,[68071,60259]),
  (191,0x28808df7f,[90533,48689]),
  (193,0x203bf7b,[78535,56701])]
private def g5_19p3 : List Row := [(197,0x420bf7f,[60617,39089]),
  (199,0x1081bb7b,[75997,45499]),
  (211,0x196df7b,[96769,81883]),
  (223,0x1023b77b,[58183]),
  (227,0x6aeb7b,[70241,64049]),
  (229,0x20000009777f,[58411,53311]),
  (233,0x301ed7f,[59693]),
  (239,0x2000000431f7b,[87809,86171]),
  (241,0x2777f,[81373,58453]),
  (251,0x2086f7f,[67499,67409]),
  (257,0xbf7b,[69611,66587]),
  (263,0xc5b7b,[75209,69203])]
private def g5_19p4 : List Row := [(269,0x937b,[76235,72383]),
  (271,0x20d7b,[76039])]
private def g5_19 : List Row := g5_19p0 ++ g5_19p1 ++ g5_19p2 ++ g5_19p3 ++ g5_19p4
private def g5_23p0 : List Row := [(29,0x114147aeffcff,[416827,195739,111499,101743]),
  (31,0xa1d5137ffbff,[466223,350099,100403]),
  (37,0x10062feff6ff,[321593,94247]),
  (41,0x18281bbeeff,[377623,288577]),
  (43,0x4443ffdeff,[385829,321509,253193]),
  (47,0x400424ffbeff,[314497,99733]),
  (53,0x8057f7eff,[224971,179119]),
  (59,0xc0973efefb,[243889,86941,66739]),
  (61,0x99799feff,[212321,183269,150551]),
  (67,0x1111d1fffb,[79427,75137]),
  (71,0x4603d7befb,[244417,224467]),
  (73,0x100008eff6ff,[210323,167267,102257])]
private def g5_23p1 : List Row := [(79,0x48f7eff,[205679,92357]),
  (83,0x21603fbfff,[180223,76801,15271]),
  (89,0x617bbefb,[141073,28393]),
  (97,0x8012081bfefb,[78779]),
  (101,0x100009bd3eff,[135283]),
  (103,0x139feff,[131009,76799,15017]),
  (107,0x54b7eff,[146191,93637]),
  (109,0x36adfff,[124799,27179]),
  (113,0xd2bfeff,[113797,25849]),
  (127,0x200009feefb,[104999,26141]),
  (131,0x2000102e3eefb,[91921,70393]),
  (137,0xb8fefb,[85147,38419])]
private def g5_23p2 : List Row := [(139,0x60bbeff,[84533]),
  (149,0x19fefb,[115807,28825]),
  (151,0x8a93beff,[96911,57347]),
  (157,0x114feff,[107333,44909]),
  (163,0x110fcefb,[93623,34943]),
  (167,0x20000345befb,[69169,57073]),
  (173,0x10000addcff,[95803,84571,61609,49207]),
  (179,0x10040fcfb,[64699,41179]),
  (181,0x24bfeff,[87977,52427]),
  (191,0xa0c3efb,[66541,44635]),
  (193,0x949efb,[74801]),
  (197,0x284b2efb,[66559,55849])]
private def g5_23p3 : List Row := [(199,0x41beff,[77813]),
  (211,0x533cfb,[69257,65561]),
  (223,0x802a6ff,[60551,50969]),
  (227,0x1121cff,[55147]),
  (229,0x2096ff,[67211,53897]),
  (233,0x40bdfb,[61561,57991]),
  (239,0x1020aff,[64399,58579]),
  (241,0x86efb,[60545]),
  (251,0x1000e47b,[69115,65473]),
  (257,0x127b,[66175])]
private def g5_23 : List Row := g5_23p0 ++ g5_23p1 ++ g5_23p2 ++ g5_23p3
private def g5_29p0 : List Row := [(31,0x4080eeff9ff,[159779,131741,63683]),
  (37,0x421012fff5ff,[305471,281363,168437]),
  (41,0x10a813fedfb,[329221,283357]),
  (43,0x303b66dfff,[294587,284213,105839]),
  (47,0x200039eebdff,[241543,104647]),
  (53,0x20000043f7dff,[223039,131983]),
  (59,0x24a8efdff,[211927,98641]),
  (61,0x201004b9fdff,[105137,69959]),
  (67,0x1100055affff,[203789,193829,136601]),
  (71,0x800401c6bdff,[95287,31573,10981]),
  (73,0x400047fdff,[184571,51347]),
  (79,0x4111cfdff,[83621,74549,45671])]
private def g5_29p1 : List Row := [(83,0x401158fedfb,[132469,43177]),
  (89,0x80000ffdfb,[140347,26251]),
  (97,0x408000bfdff,[58829]),
  (101,0x207e7dff,[98911,58027]),
  (103,0x816bbdff,[125339,94763]),
  (107,0x800005b75ff,[102451,44701]),
  (109,0x2000284fdff,[33101,23399]),
  (113,0x20104afdff,[119563,70117]),
  (127,0x2ffdff,[93749,85301]),
  (131,0x119007dfb,[104059,78943]),
  (137,0xa6eedff,[75403,49633]),
  (139,0xc015f9fb,[35375])]
private def g5_29p2 : List Row := [(149,0x3b75ff,[85333,43039]),
  (151,0x418047dfb,[63311,54941]),
  (157,0x208a71fb,[82427]),
  (163,0x52fdfb,[38351,34961,33647]),
  (167,0x2af5fb,[68455,31567]),
  (173,0xc065dfb,[70891]),
  (179,0x22f9fb,[42157]),
  (181,0x80025cdfb,[73133,64241]),
  (191,0x100000179ff,[57601,45589]),
  (193,0x100405a5fb,[38639]),
  (197,0x4020086d7f,[45757,39289]),
  (199,0x84b5ff,[65993,57479])]
private def g5_29p3 : List Row := [(211,0x1000329ff,[53129,48527]),
  (223,0x385fb,[58067,50891]),
  (227,0x757a,[56053,54721,52810]),
  (229,0x103417b,[53453]),
  (233,0x91fb,[57427,55789]),
  (239,0x1047a,[57151])]
private def g5_29 : List Row := g5_29p0 ++ g5_29p1 ++ g5_29p2 ++ g5_29p3
private def g5_31p0 : List Row := [(37,0xdfdef3ff,[242677,216157,77953]),
  (41,0x10303cf6bff,[301871,197147]),
  (43,0x8ebf7dffb,[274927,241411]),
  (47,0x40050bdebbff,[132131,74021]),
  (53,0x20001b5d7bfb,[190649,93473]),
  (59,0x21010326fbfb,[74093,61739]),
  (61,0x189dfbff,[204559,60919]),
  (67,0x119bfbff,[122767,99079]),
  (71,0x204441bbff,[140081,102659,53279]),
  (73,0x8707ebff,[116791,100483]),
  (79,0x80105077bff,[136327,7309]),
  (83,0x200038c7bfb,[101051,18401])]
private def g5_31p1 : List Row := [(89,0x5efbfb,[96557,16187]),
  (97,0x205000fbff,[124339,42853]),
  (101,0x10043fbfb,[93677,59981]),
  (103,0x2bfbff,[80209,73141]),
  (107,0x40045fbff,[96671,77477,65363]),
  (109,0xc7b3ff,[85009,23473]),
  (113,0x1c22ebfb,[109391,102995]),
  (127,0x10297bfb,[83983,41185]),
  (131,0x40222fbfb,[77069,21059]),
  (137,0x517bfb,[72893,60209]),
  (139,0x80060fbfb,[82267,47239]),
  (149,0x51bbff,[80501,66137])]
private def g5_31p2 : List Row := [(151,0x2405f9ff,[64969,36037]),
  (157,0xc83bff,[76579,40897]),
  (163,0x802000c4bfb,[67033,51829]),
  (167,0x215bfb,[40241,30581]),
  (173,0x10000151bfb,[60941,58523]),
  (179,0x5f1fb,[56723,55799]),
  (181,0x57bfb,[48109,36973]),
  (191,0x1103bff,[42149,39503]),
  (193,0x80000569fb,[66445,38371]),
  (197,0x124bff,[40133]),
  (199,0x11abfb,[54493]),
  (211,0x3bfb,[57451,52963])]
private def g5_31p3 : List Row := [(223,0x200043fb,[51673]),
  (227,0x33fb,[54827,54605]),
  (229,0x170db,[]),
  (233,0x115b,[55115,55031])]
private def g5_31 : List Row := g5_31p0 ++ g5_31p1 ++ g5_31p2 ++ g5_31p3
private def g5_37p0 : List Row := [(41,0x840049c7f7ff,[191249,187049,181031,153899,131783]),
  (43,0x20a37c7c7fb,[218287,175783,119887]),
  (47,0x100000fbfb7ff,[223241,207257]),
  (53,0x6002045c7ffb,[119759,31379]),
  (59,0x971ff7ff,[133421,109271,25187]),
  (61,0x110110b8f7fb,[176983,139759,105109,69007]),
  (67,0x12f3f7ff,[120193,86533]),
  (71,0x85d7b7ff,[138767,46763]),
  (73,0x80006df7ff,[127957,69997]),
  (79,0x20893f7fb,[9337]),
  (83,0x80008ff7ff,[91463,82751]),
  (89,0x80101a77fb,[111143,14813])]
private def g5_37p1 : List Row := [(97,0x840021f7ff,[103681,42781]),
  (101,0xa3b7fb,[98543,80105]),
  (103,0x18e77ff,[69637]),
  (107,0x600050c77ff,[81371,54773]),
  (109,0x2140020c77fb,[21013]),
  (113,0xe1de7ff,[92153,78209,62807]),
  (127,0x80101957ff,[81493,33823]),
  (131,0x100080be7ff,[69029,33749]),
  (137,0x400006bf7ff,[68879,34691]),
  (139,0x19b7fb,[45763,22075]),
  (149,0x1800000bf3fb,[35159]),
  (151,0x10002937fb,[55291,52435])]
private def g5_37p2 : List Row := [(157,0x373fb,[44305,35023]),
  (163,0x40e7fb,[58651,39619]),
  (167,0x1000b57ff,[46649,42023]),
  (173,0xa8517ff,[35291]),
  (179,0x8a76ff,[58967,48593]),
  (181,0x22777b,[53719,42961]),
  (191,0x100073ff,[54479]),
  (193,0x887fb,[49927,48823]),
  (197,0x227fb,[50693,44861]),
  (199,0x400817fb,[51013]),
  (211,0x13fb,[50125,46465])]
private def g5_37 : List Row := g5_37p0 ++ g5_37p1 ++ g5_37p2
private def g5_41p0 : List Row := [(43,0x8018437cfff,[49739,41843,29303]),
  (47,0x12221aaafff,[103669,30607]),
  (53,0x51bc6dff,[96979,76189]),
  (59,0x422405defff,[109129,92203,79831]),
  (61,0x200adebff,[128831,96641,29741]),
  (67,0x8913efff,[136511]),
  (71,0xb0000058fff,[114493]),
  (73,0x1881effb,[32381,27737]),
  (79,0x604efff,[61247,35837]),
  (83,0x180fffff,[105019,47599]),
  (89,0x8026efff,[45589,24979]),
  (97,0x1001033e7ff,[83627,76487])]
private def g5_41p1 : List Row := [(101,0xb6efff,[75169]),
  (103,0x6f4fff,[85133,51869]),
  (107,0xd0814fff,[87889,39313]),
  (109,0x2d2e7fb,[41777,15803]),
  (113,0x236ffb,[52243,36481]),
  (127,0x3166eff,[72563,44171]),
  (131,0x1000013effb,[43291]),
  (137,0x2011effb,[55687]),
  (139,0x1000000a08fff,[58379,24527]),
  (149,0x802cfff,[46789]),
  (151,0x15adfb,[43661]),
  (157,0x2022dff,[55961,31223])]
private def g5_41p2 : List Row := [(163,0x1aeff,[51209,49613]),
  (167,0x10402cbfb,[48781,41359]),
  (173,0x400080169fb,[46045,42787]),
  (179,0x86efb,[52537]),
  (181,0x10affb,[37775]),
  (191,0x40000069fb,[47623,41077]),
  (193,0x3a5fb,[49961,39929]),
  (197,0x69ff,[40867]),
  (199,0x2bfb,[42227]),
  (211,0x208bb,[45971])]
private def g5_41 : List Row := g5_41p0 ++ g5_41p1 ++ g5_41p2
private def g5_43p0 : List Row := [(47,0x200d57dfff,[53993,9179]),
  (53,0x13b5ffb,[135761,5813]),
  (59,0xaedfff,[81173,21011]),
  (61,0x1000019cffff,[150103,126037,107647]),
  (67,0x120007b5ffb,[36529,28573,6319]),
  (71,0x2033cfff,[95681,79421,10169]),
  (73,0x10fcfff,[90301,71101,45553]),
  (79,0x800000d9fff,[110437,87709]),
  (83,0x60004024dffb,[102671]),
  (89,0x200214dfff,[73427,67271,24413]),
  (97,0x4212dffb,[59557,50527,13633]),
  (101,0x102161dffb,[36779,21599])]
private def g5_43p1 : List Row := [(103,0x2000814fff,[85243,45193]),
  (107,0x8a0428ffb,[58043,27851]),
  (109,0x2108479ffb,[73111,14251]),
  (113,0x104031d7fb,[46451]),
  (127,0x1000644fff,[55921]),
  (131,0x4000082dffb,[69353,44843]),
  (137,0x11dbfb,[42689,25301,19319]),
  (139,0x158ffb,[54559,36901]),
  (149,0xd7ff,[50573,23201]),
  (151,0x80341dfb,[48109,37483]),
  (157,0x8000000547ff,[57649,47149]),
  (163,0x8068fff,[41677,33757])]
private def g5_43p2 : List Row := [(167,0x19ffb,[42149,37853]),
  (173,0x204dfb,[49499,42599]),
  (179,0x5dfb,[48095,33389]),
  (181,0x1011bff,[51241,50887]),
  (191,0x447ff,[46457,41039]),
  (193,0x800000bfb,[44173]),
  (197,0x4feb,[44567,40739]),
  (199,0xd9fb,[46477,41647])]
private def g5_43 : List Row := g5_43p0 ++ g5_43p1 ++ g5_43p2
private def g5_47p0 : List Row := [(53,0xc03f7fff,[102307,57439]),
  (59,0xd776b7ff,[53059,50503]),
  (61,0x875bfff,[123413,16691]),
  (67,0x213bfff,[121571,14009]),
  (71,0x4350bffb,[90043,9319]),
  (73,0x861c2b7fb,[58169,32429,19319]),
  (79,0x9f1ffb,[77081,63977,10613]),
  (83,0xa7befb,[87433,54367,34123]),
  (89,0x80818affb,[91957,58651]),
  (97,0x17affb,[70727,43139]),
  (101,0x142befb,[39703,11779]),
  (103,0x126bffb,[26927,22937])]
private def g5_47p1 : List Row := [(107,0x1013fff,[12373]),
  (109,0x1c89ffb,[47777,14039]),
  (113,0x900000303fff,[53239,18061]),
  (127,0x904bffb,[38999]),
  (131,0x1ebefb,[20509]),
  (137,0x14bfff,[58207,19597]),
  (139,0x2063bff,[57641,34499]),
  (149,0x30a6ff,[52189,30361]),
  (151,0x903ffb,[55421,40835,39461]),
  (157,0x42bfff,[53303]),
  (163,0x18b86fb,[40763]),
  (167,0x8020fff,[40423])]
private def g5_47p2 : List Row := [(173,0x1319fb,[33487]),
  (179,0xc9efb,[43801,32491]),
  (181,0x2000bb7b,[33017]),
  (191,0xffb,[38089,37153]),
  (193,0x214fb,[37871]),
  (197,0x10081fb,[42421,39229]),
  (199,0xa7b,[41681,41219])]
private def g5_47 : List Row := g5_47p0 ++ g5_47p1 ++ g5_47p2
private def g5_53p0 : List Row := [(59,0x403187fff,[83437,30619]),
  (61,0x2557bfb,[63347,13535]),
  (67,0x800083b77ff,[70619,11717]),
  (71,0x81777fb,[34537,28027]),
  (73,0x4000e1045fff,[26321,21107]),
  (79,0x6125ffb,[60119,34061]),
  (83,0x10004927fff,[59467,52369]),
  (89,0x302023fff,[41029,30241]),
  (97,0x800263ffb,[26237,9935]),
  (101,0x28887ffb,[30493,17389]),
  (103,0x202147fbf,[69497,16937]),
  (107,0x15ffb,[51397,23665])]
private def g5_53p1 : List Row := [(109,0x11002877ff,[38477,32261,20921]),
  (113,0x77ff,[34471,32749]),
  (127,0x20086fff,[40991,21521]),
  (131,0x237fff,[56473,41449]),
  (137,0xc7ffb,[51817,39289,38359]),
  (139,0x223dfb,[50513,23489]),
  (149,0x1001035fb,[47941,27481]),
  (151,0x2006fff,[41669]),
  (157,0x1869ff,[32537]),
  (163,0x1407fb,[33563,31547]),
  (167,0x17ff,[32239]),
  (173,0x59fb,[43387,32365])]
private def g5_53p2 : List Row := [(179,0x800025ff,[41641]),
  (181,0x24bfb,[34469]),
  (191,0x40057b,[39115,37351]),
  (193,0x80217b,[])]
private def g5_53 : List Row := g5_53p0 ++ g5_53p1 ++ g5_53p2
private def g5_59p0 : List Row := [(61,0x10400808ffff,[24821,19211]),
  (67,0x2c4a8fffb,[40475,30857]),
  (71,0x80000100ffff,[84697,13903]),
  (73,0x102c8bffb,[89477,9497]),
  (79,0x1000008b7ff,[15227]),
  (83,0x100401c6ffb,[61561]),
  (89,0x200004f7fb,[10471]),
  (97,0x2000000267ffb,[41333]),
  (101,0x10006bdfb,[27901,14551]),
  (103,0x80cefff,[60623,39101,35747]),
  (107,0x4002a05dfb,[47083,38635]),
  (109,0x108f7fb,[44741,43565])]
private def g5_59p1 : List Row := [(113,0x8000011cddfb,[29719,15817]),
  (127,0x40effb,[52529,47111]),
  (131,0x80022ed7b,[44749,26731]),
  (137,0x4000210cffb,[32089]),
  (139,0xa2ffb,[32345,30215]),
  (149,0x1000075fb,[39187,34171]),
  (151,0x4bdfb,[42179,26405]),
  (157,0x2010d5fb,[41291,34943]),
  (163,0x1065fb,[38189,37325]),
  (167,0x4000000035fb,[39301]),
  (173,0x104d7b,[33463]),
  (179,0x11fb,[35317,34735])]
private def g5_59p2 : List Row := [(181,0x41fb,[])]
private def g5_59 : List Row := g5_59p0 ++ g5_59p1 ++ g5_59p2
private def g5_61p0 : List Row := [(67,0x1021900ebff,[66889,47947,36943]),
  (71,0x4afbff,[90143,58829]),
  (73,0x6c77ff,[59881,21577]),
  (79,0x19bfff,[34729,16843]),
  (83,0x4002020effb,[27473]),
  (89,0x1000ffff,[56549,43343]),
  (97,0x48bbfb,[30397]),
  (101,0x895bff,[34403,31181]),
  (103,0x21001dffb,[57055]),
  (107,0x208c6ffb,[56249]),
  (109,0x8000011afff,[36079,33601]),
  (113,0x40c842ffb,[17747])]
private def g5_61p1 : List Row := [(127,0x853bfb,[23671,21379]),
  (131,0xa89ffb,[44063]),
  (137,0x113fff,[45347,23321]),
  (139,0x4888ffb,[28969]),
  (149,0x1040065fb,[40559,34997]),
  (151,0x200b9fb,[27673]),
  (157,0x79ff,[34039]),
  (163,0x47fb,[35491,28513]),
  (167,0xffb,[34667,34319]),
  (173,0x29fb,[34019,33941]),
  (179,0x25fb,[32195]),
  (181,0xbfb,[34093])]
private def g5_61 : List Row := g5_61p0 ++ g5_61p1
private def g5_67p0 : List Row := [(71,0x2047ffff,[78977,28871]),
  (73,0x2100001bfff,[71677,17389]),
  (79,0x415fff,[59953]),
  (83,0xabebfb,[41693]),
  (89,0x804183ffb,[27983,20399]),
  (97,0x5a6fff,[54709,44263,42697]),
  (101,0x33fff,[38921,33713]),
  (103,0x327fff,[19483,17761]),
  (107,0x835fbb,[19319]),
  (109,0x808dffb,[51511,31387]),
  (113,0x20bffb,[22637]),
  (127,0x200897ff,[36007])]
private def g5_67p1 : List Row := [(131,0x40bfff,[44027,28571]),
  (137,0xa02dbfb,[25163]),
  (139,0x297fb,[21277]),
  (149,0x133fb,[39917,35531,26267]),
  (151,0x167bf,[34081]),
  (157,0x20033fb,[33601]),
  (163,0x26fbb,[28321]),
  (167,0xf33b,[]),
  (173,0x954bb,[32783]),
  (179,0x3bb,[33017,32777]),
  (181,0x1aa,[32932,32785])]
private def g5_67 : List Row := g5_67p0 ++ g5_67p1
private def g5_71p0 : List Row := [(73,0x14097fb,[69815,36719]),
  (79,0x10019ffb,[41207]),
  (83,0x4eefb,[55687,33181]),
  (89,0x4000045ffb,[54559,37291]),
  (97,0x2002fffb,[55343,22523]),
  (101,0x40efff,[54037,48337]),
  (103,0x40042bffb,[42701,16871]),
  (107,0x27dfb,[40459,12193]),
  (109,0x202dffb,[50693]),
  (113,0x20001b7fb,[43315]),
  (127,0x242ffb,[37547,25133]),
  (131,0x8012ffb,[38047,32785])]
private def g5_71p1 : List Row := [(137,0x4077ff,[24793,23029]),
  (139,0x41dfb,[35135]),
  (149,0x37fb,[30253]),
  (151,0x4001ffb,[23057]),
  (157,0x177f,[28421,27143]),
  (163,0x7fb,[32843,32381]),
  (167,0x8f3b,[31663,29593]),
  (173,0x6fb,[])]
private def g5_71 : List Row := g5_71p0 ++ g5_71p1
private def g5_73p0 : List Row := [(79,0x41d7fb,[45943]),
  (83,0x8000eeffb,[60917,60821]),
  (89,0x218ffb,[47015,18401]),
  (97,0x200000b7ff,[46633,25807]),
  (101,0xa1d5fb,[53213,21941]),
  (103,0x40000a3b7fb,[31309,21481]),
  (107,0x4245ffb,[43229]),
  (109,0x4000084077db,[48157,19681]),
  (113,0x1e3fb,[35645,24935]),
  (127,0x2080a7ff,[19777]),
  (131,0x40202305fb,[31517,19109]),
  (137,0x42097bf,[38459,31949])]
private def g5_73p1 : List Row := [(139,0x8c107fb,[27277]),
  (149,0x155fb,[33629,26219]),
  (151,0x4bfdb,[24109]),
  (157,0x2fdf,[28759]),
  (163,0x100000026fb,[32407,29023]),
  (167,0x5fb,[30791,29531]),
  (173,0xff,[])]
private def g5_73 : List Row := g5_73p0 ++ g5_73p1
private def g5_79p0 : List Row := [(83,0x40830fff,[46727,34337]),
  (89,0x10042ffb,[20903,15731]),
  (97,0x92b6fb,[10453]),
  (101,0x4006fff,[46481,34679]),
  (103,0x880bffb,[28351,27619]),
  (107,0x4627fb,[24923]),
  (109,0x6affb,[32353]),
  (113,0x2022ffb,[22223]),
  (127,0x1000055ff,[39343,33547]),
  (131,0x40405bdf,[38081,33083]),
  (137,0x21efb,[33185,27977]),
  (139,0x400435fb,[20833])]
private def g5_79p1 : List Row := [(149,0x2000086fb,[29039,25847]),
  (151,0x435db,[31555,24043]),
  (157,0x525db,[29353]),
  (163,0x100104fa,[29797,28279]),
  (167,0x3fa,[28331])]
private def g5_79 : List Row := g5_79p0 ++ g5_79p1
private def g5_83p0 : List Row := [(89,0x80220b7fb,[37399,8209]),
  (97,0x400a32efb,[23015]),
  (101,0x4000002a4ffb,[36319,30469]),
  (103,0x8dffb,[27179,18437]),
  (107,0x20da7fb,[39841,35023]),
  (109,0xa000357fb,[41273,12959]),
  (113,0x89a7fb,[19009,13729]),
  (127,0x20c7fb,[34553]),
  (131,0x2006ffb,[31477,22105]),
  (137,0x2000810efb,[]),
  (139,0x9efb,[23399,23117]),
  (149,0x401a2fb,[23515])]
private def g5_83p1 : List Row := [(151,0x4c57b,[31565,29765]),
  (157,0x663db,[29363]),
  (163,0x60bb,[29243,27701]),
  (167,0x1fa,[28621])]
private def g5_83 : List Row := g5_83p0 ++ g5_83p1
private def g5_89p0 : List Row := [(97,0x9bdfb,[10601]),
  (101,0x1f7ff,[26269,16987]),
  (103,0x3ffb,[23201,21269,15707]),
  (107,0x227fb,[24049,20029]),
  (109,0xad7fb,[18881,17165]),
  (113,0x11b5fb,[31957,30697]),
  (127,0xdffb,[24683,24467]),
  (131,0x4bdeb,[21817]),
  (137,0x27fb,[28585,26947]),
  (139,0x18cfb,[32135,22265]),
  (149,0x11fb,[29989,26161]),
  (151,0x401ff,[25589,23213])]
private def g5_89p1 : List Row := [(157,0x13fa,[25637,25583]),
  (163,0x2eb,[27035])]
private def g5_89 : List Row := g5_89p0 ++ g5_89p1
private def g5_97 : List Row := [(101,0x97afb,[12893]),
  (103,0x1dfff,[19477,18919]),
  (107,0x205ffb,[25169,18461]),
  (109,0x73ffb,[33091,25573]),
  (113,0xcfe7b,[32621,20591]),
  (127,0x5052fb,[24385,24049]),
  (131,0x209ffb,[30281,27641]),
  (137,0x200029cbb,[19961,18845]),
  (139,0xe4fb,[27901,21433]),
  (149,0x40007fa,[26492,24929]),
  (151,0x105fb,[27241,26203]),
  (157,0x2000117a,[25528,25021])]
private def g5_101 : List Row := [(103,0xd8efb,[18401]),
  (107,0x90bff,[31627,22171]),
  (109,0x89f1fb,[27143]),
  (113,0x20fcfb,[32719,15541]),
  (127,0x210016ff,[25043,22703]),
  (131,0x25dbb,[23701,23173]),
  (137,0x10123bf,[28627,18841]),
  (139,0x808afb,[26561]),
  (149,0x85fb,[25957]),
  (151,0x920fb,[24515]),
  (157,0x7a,[24863,24737])]
private def g5_103 : List Row := [(107,0x2000000257fb,[32099,14435]),
  (109,0x801f7db,[15493]),
  (113,0xfffb,[30227]),
  (127,0x12efb,[29947,26317]),
  (131,0x34fbb,[27977,17447]),
  (137,0x8bfb,[24749,20297]),
  (139,0x80ffb,[22027]),
  (149,0x6fb,[24413,22619]),
  (151,0x7fb,[23923]),
  (157,0x1b,[24727])]
private def g5_107 : List Row := [(109,0x100000205bbb,[23663]),
  (113,0x20017ff,[31531,26437]),
  (127,0x4bfb,[27359,17555]),
  (131,0x1bfb,[23311,18475]),
  (137,0x204007bb,[24517]),
  (139,0x8015fb,[20897]),
  (149,0x6fb,[25021,23539]),
  (151,0x153b,[24527,23141])]
private def g5_109 : List Row := [(113,0x293fb,[28493,24275]),
  (127,0x89bfb,[20173]),
  (131,0x2a7fb,[22733,17705]),
  (137,0x427bb,[25667]),
  (139,0x19ff,[22387,20413]),
  (149,0x17bb,[22769]),
  (151,0x37b,[23623,23119])]
private def g5_113 : List Row := [(127,0x408efb,[26423,20711]),
  (131,0x47fb,[23629]),
  (137,0x4006fb,[24307,19081]),
  (139,0x77f,[23951,22313]),
  (149,0x157a,[23659]),
  (151,0x7b,[23351,22889])]
private def g5_127 : List Row := [(131,0x1000a01fb,[17453]),
  (137,0x48fb,[18815]),
  (139,0x2021fb,[22171])]
private def g5_131 : List Row := [(137,0x2167b,[22213,21277]),
  (139,0xcfb,[21929,20807])]
private def g5_137 : List Row := [(139,0x202fb,[20021])]
private def g7_11p0 : List Row := [(13,0x517bffffffff,[1944559,1536109,1399579,849439,789409,391141,209899,191179,87781,69331]),
  (17,0x20519ffffffff,[618251,595139,457799,454169,378479]),
  (19,0x238db7ffbffff,[1268143,944653,893017,832357,580663,558787,514417,503257,477133,34873]),
  (23,0x9217bfffeff,[639029,595349,219899,204671,187931]),
  (29,0x2212606fffdff,[803897,399467,154937,33023]),
  (31,0x1422285fffbff,[645097,481483,437377,366283]),
  (37,0x19400bbcff7ef,[690961,620419,436321,339991,217999,13681]),
  (41,0x9001569fefe7,[518747,87977]),
  (43,0x810036ffdfef,[480349,71899]),
  (47,0x4021bffbfef,[503381,353399,16361]),
  (53,0x201eef7fef,[335879,262679,140039]),
  (59,0x10e7befff7,[248033,43457])]
private def g7_11p1 : List Row := [(61,0x222138fffe7,[422497,391603,306043,61777,38977,17203]),
  (67,0x108906bffff,[234811,230281]),
  (71,0x9448e3ffef,[222347,132683]),
  (73,0x231a63ffff,[338479,82519]),
  (79,0x110021dfffef,[188107,174037]),
  (83,0x1004181fffef,[225119,104759]),
  (89,0x8080877ffef,[198557,172037,85853]),
  (97,0x323fffe7,[119191,83959]),
  (101,0x9859ffe7,[198353,149627]),
  (103,0x4287dffe7,[203869,120871]),
  (107,0x401042ffffef,[98201,23189]),
  (109,0x10491fbfef,[193003,152557])]
private def g7_11p2 : List Row := [(113,0x89fffef,[199079,163439,96749]),
  (127,0x7effef,[144511,139021]),
  (131,0x900c2217ffe7,[89333,35837]),
  (137,0x8c31fffef,[126419,90131,84869]),
  (139,0x329ffff,[153253,27277]),
  (149,0x80200cfefe7,[139907,120833]),
  (151,0x2000048975fe7,[154357]),
  (157,0x281bffe7,[136381,100501]),
  (163,0x1000804957ff7,[125731,125221]),
  (167,0x10010008bffe7,[121379,75941]),
  (173,0x100120b7fef,[123581,116639]),
  (179,0x900024ffe7,[106703,54227])]
private def g7_11p3 : List Row := [(181,0x4102203ffef,[67987,46567]),
  (191,0x100200477fe7,[96737,96113,45413]),
  (193,0x1000d35fe7,[57271]),
  (197,0x257fe7,[93281,50771]),
  (199,0x4000209ffe7,[105673]),
  (211,0x1000008b7fef,[104053,74377]),
  (223,0x10402ffe7,[103219,79429]),
  (227,0x1bffe7,[90221,57689]),
  (229,0x800aaffef,[92077,69493]),
  (233,0x247fde7,[75581]),
  (239,0x8a27fe7,[105503,77933]),
  (241,0x267ff7,[95947,73387])]
private def g7_11p4 : List Row := [(251,0x408efe7,[76103,66803]),
  (257,0x59d7ef,[88091,78569]),
  (263,0x166be7,[82931,75269]),
  (269,0x1efe7,[75833,75617]),
  (271,0x8000237e7,[91993]),
  (277,0x8000017fe7,[76831]),
  (281,0x11b3e7,[89627,87443]),
  (283,0x5fe6,[82339,80239]),
  (293,0x81667,[86561])]
private def g7_11 : List Row := g7_11p0 ++ g7_11p1 ++ g7_11p2 ++ g7_11p3 ++ g7_11p4
private def g7_13p0 : List Row := [(17,0x4c6ff7ffff9f,[1261483,1014787,927133,910237,782857,348913,340033,291157]),
  (19,0x1148d6fffffdf,[922769,769949,686459,552179,336659,308939]),
  (23,0x4096f77fffdf,[847447,608593,257527]),
  (29,0x6d02efefddf,[461341,413689,394309,245881,190261]),
  (31,0x830b3bfffbf7,[674351,551711,312659,51581]),
  (37,0x110024fff7ff,[320393,264923,74777,50723]),
  (41,0x102404dfeff7,[510709,264379,264361,56809]),
  (43,0xb6f6ddfdf,[109217,103823,62483]),
  (47,0x10020e9efbff7,[375223,181117]),
  (53,0x8a7797fd7,[368323,232663,170917,55963]),
  (59,0x1000243effdf,[298861,229951]),
  (61,0x101415435ffff,[285101,211721])]
private def g7_13p1 : List Row := [(67,0x2000a29bffd7,[77057,11783]),
  (71,0x20804423fff7,[267781]),
  (73,0x684cdffdf,[293177,93707,63743]),
  (79,0x10000695bfff7,[194891,14699]),
  (83,0x289bdefd7,[264223,220333,102103]),
  (89,0x103dffd7,[212791,204841,136681,103069]),
  (97,0x1833ffd7,[113537,110183]),
  (101,0x496cfff7,[202129]),
  (103,0x835ffd7,[36473,24617]),
  (107,0x80017b7fd7,[139747]),
  (109,0x10309ffd7,[162221,32939]),
  (113,0x21004dffd7,[162373,122767,50173])]
private def g7_13p2 : List Row := [(127,0x881bffdf,[91367,56087]),
  (131,0x800c5fff7,[108421,51241]),
  (137,0x204a7ffd7,[92683,61723]),
  (139,0x20082dffd7,[141179]),
  (149,0xb9f7df,[43609,35611]),
  (151,0x8020143bedf,[144479,126839]),
  (157,0x389efd7,[112793,72167]),
  (163,0x811ffd7,[117497,55073]),
  (167,0x12ffdd7,[85363,42403]),
  (173,0x200001033ffdf,[102337,91183]),
  (179,0x400643ff7,[96709]),
  (181,0x8002200ffd7,[112019,101411,95279])]
private def g7_13p3 : List Row := [(191,0xe9bfdf,[80071,68461]),
  (193,0x67ff7,[62903,41453]),
  (197,0x22497fd7,[56893,47083]),
  (199,0x400852f7d7,[86081]),
  (211,0x845fdf,[94319,91499]),
  (223,0x7f6df,[94613,93893]),
  (227,0x1017fdf,[91897,77617]),
  (229,0x4047fd7,[75479,64829]),
  (233,0x4679ad7,[79693,58963]),
  (239,0x11bfd7,[]),
  (241,0x1e02fd7,[70181]),
  (251,0x105fd7,[71221])]
private def g7_13p4 : List Row := [(257,0x4f3d7,[78073,67273]),
  (263,0x8efd7,[81217,73363]),
  (269,0x20125d7,[80269,72379]),
  (271,0x4087d7,[80129]),
  (277,0x81d7,[78563,78467])]
private def g7_13 : List Row := g7_13p0 ++ g7_13p1 ++ g7_13p2 ++ g7_13p3 ++ g7_13p4
private def g7_17p0 : List Row := [(19,0x3cd5ffffff7,[649939,494959,245041,229969,190459]),
  (23,0x2c5277fffebf,[701927,699233,32897]),
  (29,0x17ffffdbf,[361541,99851,14939,5549]),
  (31,0x24051d4ffbbf,[343279,211129,72049]),
  (37,0x80035efffb7,[332257,328093,180157]),
  (41,0x228056dfefb7,[137219,91391,51041,5459]),
  (43,0x41182dfffb7,[187507,46663]),
  (47,0x415afffff,[353627,266813,249773,216347,158747,95807]),
  (53,0x200b56777fb7,[218327,140597,107927]),
  (59,0x9022ceffbf,[207671,52469,15809]),
  (61,0x60a1fcfbb7,[262579,214219]),
  (67,0x1008cd67fbf,[228073,126727,66277])]
private def g7_17p1 : List Row := [(71,0x8c7ffb7,[155861,35129]),
  (73,0x4000054effbf,[106627,82417]),
  (79,0x821ecffb7,[61339,35821]),
  (83,0x129dbfb7,[158687,13337]),
  (89,0x10416e6fb7,[148301,49139]),
  (97,0x2002f7ff7,[165283,67447]),
  (101,0x2400022ffb7,[147431,63611]),
  (103,0x4200146efff,[116707,102913]),
  (107,0x5000785fbf,[110273]),
  (109,0x2028affbf,[144439]),
  (113,0x8189dffb7,[130973,127577]),
  (127,0x271efbf,[105913,88147,79003])]
private def g7_17p2 : List Row := [(131,0x200085cffbf,[126251,126041,79451]),
  (137,0x2011067fb7,[84743]),
  (139,0x4000021fff7,[120739,75901]),
  (149,0x8287fbf,[101399,61961]),
  (151,0x400081affb7,[40759,32839]),
  (157,0x200058ffb7,[53137]),
  (163,0x8000ffff,[66667,50287]),
  (167,0x807f7bf,[71483,31463]),
  (173,0x88327fbf,[76343,43037]),
  (179,0x801a1fb7,[46499,40061]),
  (181,0x22ffb7,[40039,38959]),
  (191,0x24ffb7,[86591])]
private def g7_17p3 : List Row := [(193,0x2ebbf,[82657,48907]),
  (197,0x608dfbf,[77477]),
  (199,0x532ff7,[48199,41641]),
  (211,0x506fb7,[55801]),
  (223,0x100000497b7,[58423]),
  (227,0x177b7,[63977,59723]),
  (229,0x187e37,[65779,61489]),
  (233,0x46b3b7,[70757,63473]),
  (239,0x8613b7,[60479]),
  (241,0x8fb7,[]),
  (251,0x1000001ab7,[65489])]
private def g7_17 : List Row := g7_17p0 ++ g7_17p1 ++ g7_17p2 ++ g7_17p3
private def g7_19p0 : List Row := [(23,0x540638fffe7f,[528739,364339,285841,34789]),
  (29,0x52c55ddafd7f,[216373,155203,138997]),
  (31,0x10707fdff77,[70553]),
  (37,0x4afdbf7f7,[399911,291539,42869]),
  (41,0x20cd91ffef77,[280327,102133]),
  (43,0x6a73bdf7f,[337769,305321,7991]),
  (47,0x8b56dbf77,[287449,274831,66931]),
  (53,0x8471fff7f,[253321,43579]),
  (59,0x20820fcff77,[244723,157747,50797]),
  (61,0x82801f5ff77,[212507,204857,64373]),
  (67,0xb563ff7f,[199691,191531,135761,61379]),
  (71,0x5887ff7f,[202567,125743])]
private def g7_19p1 : List Row := [(73,0x5aff77f,[152531,95129,33191]),
  (79,0x814bfff7,[189887,123737]),
  (83,0x4000001fdf77,[72691,50851]),
  (89,0x20001fff77,[147253,95317]),
  (97,0x10244d7f7f,[142391,65141]),
  (101,0xdc6ff77,[74827,38503]),
  (103,0x183cffff,[101141,25541]),
  (107,0x135f77f,[140149,45499]),
  (109,0x2000000fff77,[64673]),
  (113,0x80001033ff77,[75451,53011]),
  (127,0xa10aff77,[62819]),
  (131,0x110eff7f,[49663,36997])]
private def g7_19p2 : List Row := [(137,0x6483ff77,[92671,20269]),
  (139,0x8024abf77,[104237,31223]),
  (149,0x12073bf77,[26437]),
  (151,0x41873f77,[73907,49223]),
  (157,0x107ff7f,[82499,82469]),
  (163,0x243ef77,[57419,38651]),
  (167,0x824095f7f,[53419,41449]),
  (173,0x365f77,[86659,33619]),
  (179,0x40010017f77,[82573,56767,49573]),
  (181,0x200e07f77,[54287]),
  (191,0x200029f7f,[64327]),
  (193,0x1000009fb77,[59801,40841])]
private def g7_19p3 : List Row := [(197,0x403f77,[54541]),
  (199,0x60001f577,[70487]),
  (211,0x23f77,[55247,52673]),
  (223,0x404777,[64349,51101]),
  (227,0x882f77,[63721]),
  (229,0x5777,[57107,55217]),
  (233,0x10440777,[60889,56851]),
  (239,0x1f77,[59893,58147]),
  (241,0xc377,[59273])]
private def g7_19 : List Row := g7_19p0 ++ g7_19p1 ++ g7_19p2 ++ g7_19p3
private def g7_23p0 : List Row := [(29,0x242b07ffef7,[262319,104891]),
  (31,0x844262ffaf7,[289111,204229]),
  (37,0x2022bff36f7,[317953,129847,87253]),
  (41,0x4b71feef7,[276779,212759,165629]),
  (43,0x4018a9575ef7,[248503,231853]),
  (47,0x80222247beff,[253907,230663,93053,34607]),
  (53,0x1027df7eff,[126443,116933]),
  (59,0x8dcfeff,[133379,129869,123941,117209]),
  (61,0x400003dfef7,[139861,109051]),
  (67,0x4802b9fef7,[116923,85783]),
  (71,0x400827fef7,[71171,70841]),
  (73,0x800002aff6f7,[126733,82033,8467])]
private def g7_23p1 : List Row := [(79,0x200201a6ff7,[136531,86611,68791]),
  (83,0x58cfeff,[111557,67187,36893]),
  (89,0x4433e7ef7,[130859,69221]),
  (97,0x42002983eff,[31747]),
  (101,0x18feff,[64709,43271]),
  (103,0x110deef7,[52903,21517]),
  (107,0xb27ef7,[64547,32573]),
  (109,0x18feff,[107509,59791]),
  (113,0x108bfef7,[66383,17933]),
  (127,0x2fef7,[41953]),
  (131,0x400007b3ef7,[69539]),
  (137,0x10983ef7,[80573,80213])]
private def g7_23p2 : List Row := [(139,0x409fef7,[56011]),
  (149,0x10356f7,[52961,44171]),
  (151,0x2fbef7,[44461,34129]),
  (157,0x201113ff7,[47287,32983]),
  (163,0x4011826ff,[26893]),
  (167,0x4037ef7,[65027,64853]),
  (173,0x625ef7,[40493,38387]),
  (179,0x1011eff,[50279,32609]),
  (181,0x1041aef7,[50851,38149]),
  (191,0x20015ef7,[58169,49289]),
  (193,0x211ef7,[54493]),
  (197,0x23ef7,[60623,45887])]
private def g7_23p3 : List Row := [(199,0x4466f7,[59689,46249]),
  (211,0x20ef7,[57961,45649]),
  (223,0x20022f7,[50527,49867]),
  (227,0x38f7,[51893]),
  (229,0x40277,[53221])]
private def g7_23 : List Row := g7_23p0 ++ g7_23p1 ++ g7_23p2 ++ g7_23p3
private def g7_29p0 : List Row := [(31,0x625bf79f7,[303157,136837,78757]),
  (37,0x1200441dfd5f7,[233221,228601]),
  (41,0x8028bf6df7,[137537,112583]),
  (43,0x108c1fdfff,[212089,98191]),
  (47,0x4002099fbdf7,[153581,91361]),
  (53,0x10028067a7df7,[12239]),
  (59,0x190029fdf7,[151337,100337,15677]),
  (61,0x80103851ddff,[10627]),
  (67,0x947bfdf7,[109639,21529]),
  (71,0x41444fdf7,[128963,51047]),
  (73,0x210424fdf7,[49789]),
  (79,0x49fdf7,[83887,36433])]
private def g7_29p1 : List Row := [(83,0x102017fdff,[104459,77489,28961,26339]),
  (89,0x1001fdff,[42743,37847]),
  (97,0x93cbdf7,[77689,51061]),
  (101,0x200034ddff,[37097]),
  (103,0x5dedff,[70531]),
  (107,0x41dfdff,[79259,19559]),
  (109,0x326fdff,[50593,42043]),
  (113,0x808027edf7,[80021]),
  (127,0x442ddff,[43921,27919]),
  (131,0x22fdf7,[64553,28433]),
  (137,0x36f9f7,[66791,62609]),
  (139,0x7b9f7,[51577,48163])]
private def g7_29p2 : List Row := [(149,0x67df7,[36947]),
  (151,0x10000879f7,[44443,36403]),
  (157,0x80000112dff,[53281,30271]),
  (163,0x400ddf7,[57859,47581]),
  (167,0x80000fdf7,[41651]),
  (173,0x100003c9f7,[44861,36821]),
  (179,0x10f9f7,[41813,38903]),
  (181,0x400395f7,[44107]),
  (191,0x20000df7,[50993,41117]),
  (193,0x119f7,[49009]),
  (197,0x2dff,[49559,43481]),
  (199,0xa5f7,[48157,47497])]
private def g7_29p3 : List Row := [(211,0x1577,[45697,44683])]
private def g7_29 : List Row := g7_29p0 ++ g7_29p1 ++ g7_29p2 ++ g7_29p3
private def g7_31p0 : List Row := [(37,0x1028bff3ff,[113969,106241,43409]),
  (41,0x20001331cbff,[134587,95743]),
  (43,0x829993dbff,[176021,155861,105641]),
  (47,0x402208fbbf7,[111769,20431]),
  (53,0x801286b7bf7,[167821,83821]),
  (59,0x12a6fbf7,[136453,25183]),
  (61,0x400224fbf7,[73883,69317,29717]),
  (67,0x90323bbf7,[106529,27809]),
  (71,0x527bbff,[114493,23563]),
  (73,0x42445bbf7,[101081,72701]),
  (79,0x545fbf7,[92153,84413]),
  (83,0x8177bf7,[37429,21001])]
private def g7_31p1 : List Row := [(89,0x802bebff,[90127,22093]),
  (97,0x10003bff7,[75329,27701]),
  (101,0x80088a239f7,[61177,19153]),
  (103,0x22043fbf7,[45659,36479]),
  (107,0x400e51bf7,[79681,28729]),
  (109,0x85dbff,[14747,12953]),
  (113,0x8057bf7,[76261,29071]),
  (127,0x20018dbf7,[44171]),
  (131,0x5f9f7,[41467,33673]),
  (137,0x301f9f7,[51001,24511]),
  (139,0x20000008dbf7,[34217,29873]),
  (149,0x60f3f7,[41953])]
private def g7_31p2 : List Row := [(151,0x24fbf7,[39437]),
  (157,0x6bf7,[55961,36611]),
  (163,0x14004f377,[46061,30089]),
  (167,0x2859f7,[47341]),
  (173,0x41bf7,[49741]),
  (179,0x4073f7,[39367]),
  (181,0x1000119f7,[47987,37163]),
  (191,0x449b77,[39913]),
  (193,0x40bf7,[44549,38231]),
  (197,0x5b77,[]),
  (199,0x21f7,[43937,42683])]
private def g7_31 : List Row := g7_31p0 ++ g7_31p1 ++ g7_31p2
private def g7_37p0 : List Row := [(41,0x900000cff7ff,[185401,151729,112471]),
  (43,0x937d7ff,[142403,110813,31253]),
  (47,0x402593b7ff,[22093,15667]),
  (53,0x3cb57ff,[59497,52363,6667]),
  (59,0x10060060f7f7,[82549,69349]),
  (61,0x1000026977f7,[111641,65009]),
  (67,0xa9bf7f7,[87323,80543,23087]),
  (71,0x24397f7,[68599,50539]),
  (73,0x8c88f5f7,[87977,76757,51383]),
  (79,0x140cf7f7,[21581,21089]),
  (83,0x2503e7f7,[75613,10177]),
  (89,0x361f7ff,[82219,50689])]
private def g7_37p1 : List Row := [(97,0x1043a7f7,[21773]),
  (101,0x81757ff,[31489,29719,17239]),
  (103,0x10000eb97ff,[58853,11597]),
  (107,0x62d7f7,[66043,55813]),
  (109,0x8dd7f7,[31709]),
  (113,0x28105a7f7,[39703]),
  (127,0x10100000317f7,[28157]),
  (131,0x2ab7f7,[20149]),
  (137,0x200001617f7,[45967,40363]),
  (139,0x102a7ff,[45341,34319]),
  (149,0x3275f7,[28771]),
  (151,0x1d7ff,[35999,35771])]
private def g7_37p2 : List Row := [(157,0xdc3ff,[46523,41273]),
  (163,0x200100001c7f7,[43913]),
  (167,0x2000c5f7,[45403,31063]),
  (173,0x1040094f7,[40663]),
  (179,0x30a0012f7,[37951]),
  (181,0x1095d7,[42179,37691]),
  (191,0x6f7,[37339,37261]),
  (193,0x6d7,[38717,38453]),
  (197,0x236,[39148,38968])]
private def g7_37 : List Row := g7_37p0 ++ g7_37p1 ++ g7_37p2
private def g7_41p0 : List Row := [(43,0x8815acff7,[132289,98101]),
  (47,0x40847aff7,[103331,81671,60209]),
  (53,0x805003f2ff7,[119129,14759]),
  (59,0x1a0e6ff7,[66527,61613]),
  (61,0x8004070eff7,[73363,12697]),
  (67,0x2012cff7,[57679,49849]),
  (71,0x4efff,[71177,31193]),
  (73,0x40081e7ff,[61471,15361]),
  (79,0x95cfff,[60043,40507]),
  (83,0x5eff7,[58859,21851]),
  (89,0x22e7ff,[54293,51413]),
  (97,0x18a0cff7,[68659,63601])]
private def g7_41p1 : List Row := [(101,0x112eff7,[24077,18353]),
  (103,0x803ebf7,[64291,59149]),
  (107,0x1567f7,[42821,32321]),
  (109,0x211eff7,[53593,52453]),
  (113,0x1000367f7,[48281,41909]),
  (127,0x400003e7f7,[51379,38971]),
  (131,0x3014ff7,[51263,35993]),
  (137,0x400032ef7,[49499,40259]),
  (139,0x1001a7f7,[27967]),
  (149,0x607ff,[40253,39293]),
  (151,0x84000ff7,[23743]),
  (157,0x408ff7,[33589])]
private def g7_41p2 : List Row := [(163,0xfff,[34729,34429]),
  (167,0x287df,[29639]),
  (173,0x100cf7,[34631,30551]),
  (179,0x4bf7,[38243,37463]),
  (181,0x2003f7,[36973,34297]),
  (191,0x20,[36482])]
private def g7_41 : List Row := g7_41p0 ++ g7_41p1 ++ g7_41p2
private def g7_43p0 : List Row := [(47,0x68b9ff7,[138277,34297]),
  (53,0x45d75ff7,[103993,69583]),
  (59,0x256ddff,[42181,8329]),
  (61,0x40c9dfff,[79181,55859]),
  (67,0x21adfff,[78077,24023]),
  (71,0x806dfff,[68449]),
  (73,0x445dff7,[82307,76223]),
  (79,0x10200009dfff,[45761]),
  (83,0x80158dff,[75937,27967]),
  (89,0x46cff7,[21319,21259]),
  (97,0x38cff7,[53543,35603]),
  (101,0x198cfbf,[42421,38911])]
private def g7_43p1 : List Row := [(103,0x1003cdf7,[47813,10853]),
  (107,0x8dff7,[20707]),
  (109,0x1105df7,[43169,22961]),
  (113,0x2adff7,[44887]),
  (127,0x281ff7,[49523,45677]),
  (131,0x20319ff7,[32719,17539]),
  (137,0xc19bf7,[27847]),
  (139,0x401ff7,[33581]),
  (149,0xdff7,[36661,30871]),
  (151,0x414df7,[42329,29429]),
  (157,0x10ff7,[34613]),
  (163,0x202049f7,[38873,31643])]
private def g7_43p2 : List Row := [(167,0x4049f7,[33427]),
  (173,0x4df7,[37123,35797]),
  (179,0x3f7,[36979,36211]),
  (181,0x18ad7,[34691])]
private def g7_43 : List Row := g7_43p0 ++ g7_43p1 ++ g7_43p2
private def g7_47p0 : List Row := [(53,0x31132ff7,[86837,67523,42773]),
  (59,0x9426bff7,[75161,70739]),
  (61,0x400498bff7,[81979,58951]),
  (67,0x100bbff7,[90313,39187]),
  (71,0x405bff7,[80501,78431]),
  (73,0x8000043bdff,[64963,27007]),
  (79,0x6513ff7,[45319,7069]),
  (83,0x100004bbf7,[38033,29453]),
  (89,0x20105bdf7,[45989,42989]),
  (97,0x453ff7,[15073]),
  (101,0x452ff7,[37001]),
  (103,0x10398ef7,[45763])]
private def g7_47p1 : List Row := [(107,0x420038ff7,[55277,28973]),
  (109,0x400024abf7,[46441,40279]),
  (113,0xd526f7,[44537]),
  (127,0x9bff7,[23767,16363]),
  (131,0x20443ff7,[35129]),
  (137,0x800012ef7,[37823]),
  (139,0x2b6f7,[26311,23449]),
  (149,0x42adf7,[22679]),
  (151,0x200000010ff7,[30829,26839]),
  (157,0x30bf7,[38113,32587]),
  (163,0x87f7,[31783,31387]),
  (167,0x87f7,[32753])]
private def g7_47p2 : List Row := [(173,0x1011f7,[34163]),
  (179,0x10f7,[33641,32231]),
  (181,0xa57,[33289])]
private def g7_47 : List Row := g7_47p0 ++ g7_47p1 ++ g7_47p2
private def g7_53p0 : List Row := [(59,0x26c7fff,[38021,32189]),
  (61,0x80620343ff7,[39379,4861,4219]),
  (67,0x800021237ff,[55207]),
  (71,0x857fd7,[57941,31079]),
  (73,0x10407bff,[56437,19543]),
  (79,0x2497ff7,[47911,8731]),
  (83,0x40032ff7,[64037]),
  (89,0x200377f7,[30551,22091]),
  (97,0x283ff7,[16483]),
  (101,0x202a3df7,[32801]),
  (103,0x60232fd7,[29023]),
  (107,0x205ff7,[48443,18497])]
private def g7_53p1 : List Row := [(109,0x67ff,[34381,22039]),
  (113,0x10013ff7,[16547]),
  (127,0x204ff7,[40237,19027]),
  (131,0x20001016fd7,[26111]),
  (137,0x2014bf7,[21707]),
  (139,0x803ef7,[34261,31081]),
  (149,0x123ff,[32621,30689]),
  (151,0x157f7,[29389]),
  (157,0x5bd7,[33817]),
  (163,0x2043f7,[31243,27823]),
  (167,0x303d7,[31643]),
  (173,0x10f7,[30707,30323])]
private def g7_53 : List Row := g7_53p0 ++ g7_53p1
private def g7_59p0 : List Row := [(61,0x208002d0bbf7,[73603,3847]),
  (67,0x4400012fff7,[63211,37591]),
  (71,0x9861ff7,[58103,20513]),
  (73,0x9900e5f7,[64231,17041]),
  (79,0x400486dff,[55483,22783]),
  (83,0x200000fdf7,[49121,9011]),
  (89,0x807cdff,[51797,41243]),
  (97,0xc05ff7,[11719]),
  (101,0x1008b7ff,[31313,23843]),
  (103,0xc0dbf7,[45109,14701]),
  (107,0x3dff,[16871]),
  (109,0x8bff7,[30763])]
private def g7_59p1 : List Row := [(113,0x10805bf7,[24281,17099,13181]),
  (127,0x1d5f7,[26641,17761]),
  (131,0x402045cf7,[34283]),
  (137,0x49dbf,[33749]),
  (139,0x43cf7,[23143,20203]),
  (149,0x23dd7,[32117,22733]),
  (151,0x207f7,[25417,24097]),
  (157,0x2dd7,[30211,29239]),
  (163,0x286b7,[29599,27019]),
  (167,0xf7,[28871,28529])]
private def g7_59 : List Row := g7_59p0 ++ g7_59p1
private def g7_61p0 : List Row := [(67,0x125209bff,[14141,8681]),
  (71,0x1000258bf7,[42457,6343]),
  (73,0x100200e1b3f7,[33719]),
  (79,0x8085dbf7,[32993]),
  (83,0x180051bf7,[38041]),
  (89,0x40000505bf7,[46177,8707]),
  (97,0x47bf7,[19841,9941]),
  (101,0x2040cbf7,[41347,16633]),
  (103,0x47bf7,[25889,15641]),
  (107,0x106ff7,[22141]),
  (109,0xc3ff7,[28967]),
  (113,0x417bf7,[22189])]
private def g7_61p1 : List Row := [(127,0x48ff7,[25331,21899]),
  (131,0x8000049ff7,[29833,17587]),
  (137,0x50bbf,[32029,23209]),
  (139,0x40480ef7,[29027]),
  (149,0xa3fe,[30187]),
  (151,0x17f7,[27977,25523]),
  (157,0x23f7,[29339,25121]),
  (163,0x3f6,[28211,27986]),
  (167,0x8036,[])]
private def g7_61 : List Row := g7_61p0 ++ g7_61p1
private def g7_67p0 : List Row := [(71,0x20037ff7,[34039,32719]),
  (73,0x8041000137f7,[54683,15413,10067]),
  (79,0x800442dbff,[18281]),
  (83,0xa2ff7,[30037,24793]),
  (89,0x132ff7,[43399,24121]),
  (97,0x40fff7,[34367,32693]),
  (101,0x50083db7,[24001,19579]),
  (103,0x203ff7,[13523]),
  (107,0x31fb7,[23383,21397]),
  (109,0x80bff7,[28541,13331]),
  (113,0x14936f7,[29137,26893]),
  (127,0x804116f7,[21713])]
private def g7_67p1 : List Row := [(131,0x800007ff7,[28069,17299]),
  (137,0xdfb7,[21013,19567]),
  (139,0xff7,[28349,27551]),
  (149,0x7f7,[26791,25651]),
  (151,0x46f7,[26681,25031]),
  (157,0x222d7,[25763])]
private def g7_67 : List Row := g7_67p0 ++ g7_67p1
private def g7_71p0 : List Row := [(73,0x337f7,[25849,10831]),
  (79,0x435ff7,[45613,21997]),
  (83,0x114df7,[40259,29399]),
  (89,0x100164df7,[24113,21143]),
  (97,0x16ff7,[26431]),
  (101,0x2fdf7,[34337]),
  (103,0x115eff,[21121]),
  (107,0x44bf7,[21161,19379]),
  (109,0x109ff7,[25603,13873]),
  (113,0x1fff,[32321,18539]),
  (127,0x2113f7,[16519]),
  (131,0x391ff,[29207,23957])]
private def g7_71p1 : List Row := [(137,0x28fd7,[24269,21851]),
  (139,0x1bf7,[21163]),
  (149,0x1005f7,[26837,22277]),
  (151,0xb3f,[24373,23977]),
  (157,0x8d7,[25579,24781])]
private def g7_71 : List Row := g7_71p0 ++ g7_71p1
private def g7_73p0 : List Row := [(79,0xfff7,[49019,33749]),
  (83,0xae7f7,[37117]),
  (89,0x80000001f5f7,[15919]),
  (97,0x8057f7,[24383]),
  (101,0x2000005ff7,[35149,20101]),
  (103,0x400003adb7,[25847]),
  (107,0x68b7f7,[35047,24223]),
  (109,0x50127f7,[29879,22691]),
  (113,0x533f7,[26077]),
  (127,0x8035ff,[29033,21893]),
  (131,0xe5f7,[17359]),
  (137,0x1c3b7,[25417,18787])]
private def g7_73p1 : List Row := [(139,0x3777,[24821,22091]),
  (149,0x50f7,[24589,22471]),
  (151,0x241b7,[25499,24029]),
  (157,0xb6,[24917,24683])]
private def g7_73 : List Row := g7_73p0 ++ g7_73p1
private def g7_79p0 : List Row := [(83,0x3cdf7,[37189,9751]),
  (89,0x100800147ff,[8527]),
  (97,0x81ff7,[24569,23201]),
  (101,0x8090ff7,[13963,10717]),
  (103,0x105ff7,[]),
  (107,0x31ff7,[24751]),
  (109,0x327ff,[30497,26783]),
  (113,0x20000004aff7,[16639]),
  (127,0x97f7,[27449]),
  (131,0x4421bd7,[20353,19177]),
  (137,0x28ef7,[19951]),
  (139,0x10103f7,[22427])]
private def g7_79p1 : List Row := [(149,0x80177,[23827,22603]),
  (151,0x477,[23423,23123])]
private def g7_79 : List Row := g7_79p0 ++ g7_79p1
private def g7_83 : List Row := [(89,0x44df7,[25241,18959]),
  (97,0x80e7f7,[14077]),
  (101,0x9837f7,[16019]),
  (103,0x80e7f7,[27433,25297]),
  (107,0x120ff7,[28967]),
  (109,0x40020ff7,[11971]),
  (113,0x1000000002fff,[16433]),
  (127,0x2203f7,[24223,16987]),
  (131,0x48df7,[19319]),
  (137,0x4000425b7,[20093]),
  (139,0xef7,[24181,23929]),
  (149,0x177,[22631])]
private def g7_89 : List Row := [(97,0x467f7,[12439]),
  (101,0x8b9f7,[21557,15083]),
  (103,0x4d5f7,[14689]),
  (107,0x800004ff7,[23429,11699]),
  (109,0x1a5ff,[27007,21757]),
  (113,0x401a5f7,[26051]),
  (127,0x215f7,[23371,23209]),
  (131,0x4dff,[22877]),
  (137,0x15f7,[23291]),
  (139,0x19f7,[21733,20407])]
private def g7_97 : List Row := [(101,0x1197f7,[20479,16249]),
  (103,0x182fdf,[25367,18077]),
  (107,0x80001103f7,[17863]),
  (109,0x67f7,[19571,19469]),
  (113,0x20f77,[15427]),
  (127,0x17f6,[23117]),
  (131,0x88f37,[18721]),
  (137,0x10677,[20707]),
  (139,0x4276,[20489,20279])]
private def g7_101 : List Row := [(103,0x803df7,[21391,14449]),
  (107,0x10c5f7,[19391,16109]),
  (109,0x1011df7,[15733]),
  (113,0x4df7,[23909,13151]),
  (127,0x37b7,[17869,16879]),
  (131,0x20000040bb7,[20333]),
  (137,0x8cb7,[19601]),
  (139,0x1b7,[19963,19363])]
private def g7_103 : List Row := [(107,0x102643f7,[13483,12667]),
  (109,0x8027f7,[16871]),
  (113,0x401046f7,[16723,16087]),
  (127,0x2fb7,[21383,18413]),
  (131,0x2fd7,[21139]),
  (137,0xcb7,[19237,18973]),
  (139,0x100237,[19571])]
private def g7_107 : List Row := [(109,0x55f7,[19699,12301]),
  (113,0x36f7,[23333,18233]),
  (127,0xaf7,[16723]),
  (131,0x200ab7,[18569,17999]),
  (137,0x4b6,[19367,18872])]
private def g7_109 : List Row := [(113,0x1b377,[22699,21139]),
  (127,0x106f7,[20021,19991]),
  (131,0x3f7,[17263]),
  (137,0x4b6,[18871])]
private def g7_113 : List Row := [(127,0x23f7,[18493]),
  (131,0x1357,[18449,17489])]
private def g7_127 : List Row := [(131,0x6,[17164])]
private def g11_13p0 : List Row := [(17,0x215bfffffef,[611459,568619,237659]),
  (19,0x150d3f77ffdf,[628987,471157,104413]),
  (23,0x11135dffecf,[419429,398219,257561,176279,166631,142091]),
  (29,0x204266d77fdcf,[404543,278897,240953,228857]),
  (31,0x80c86a3dfbcf,[394423,177283,59497]),
  (37,0x1017dfffff,[338089,237079,226141,32101]),
  (41,0x604e3fefdf,[219983,154673,111833]),
  (43,0x220ed7dfcf,[319819,276841,86029]),
  (47,0x883cb7bfff,[244889,9851]),
  (53,0x200040b77fcf,[212411,171029,51869]),
  (59,0x10ae4ffdf,[221783,8297]),
  (61,0x47adffcf,[193057,45427])]
private def g11_13p1 : List Row := [(67,0x5001420bffef,[195271,28381]),
  (71,0x9717efcf,[72593,66407]),
  (73,0x18905c3ffcf,[106219,75181]),
  (79,0x200015c9ffcf,[135637,89617]),
  (83,0xbfffdf,[150641,52259]),
  (89,0x100063ffcf,[73187]),
  (97,0x102b5dfcf,[122389]),
  (101,0x10fdffcf,[55337,40247]),
  (103,0x2213ffcf,[25111]),
  (107,0x37e77cf,[109469,35111]),
  (109,0x42026bfcf,[69163]),
  (113,0x10001dffcf,[105941,34709])]
private def g11_13p2 : List Row := [(127,0x1001006dfcf,[95791,80839,56509]),
  (131,0x1419adfcf,[98807,25103]),
  (137,0x1202015f6cf,[94541,82211]),
  (139,0x80004bbfcf,[94207,56743]),
  (149,0x1220f7ff,[53087,23393]),
  (151,0x20000103e5fcf,[29503]),
  (157,0x200808447fcf,[54889]),
  (163,0x745e7cf,[78781,62359,51439]),
  (167,0x22ffcf,[77561]),
  (173,0x8027dfcf,[55721]),
  (179,0x410cfcf,[53807]),
  (181,0x40677cf,[75763,48253])]
private def g11_13p3 : List Row := [(191,0x1864ff4f,[49367,48947]),
  (193,0x114f7cf,[72001,48481]),
  (197,0x60d7cf,[62249,58049]),
  (199,0xbdcf,[61987]),
  (211,0x4405fcf,[61057,59863,58687]),
  (223,0x2000d7cf,[55759]),
  (227,0x400907cf,[51809]),
  (229,0xa13ef,[59077,57163]),
  (233,0x63cf,[57419,54389]),
  (239,0x2000005cf,[57377])]
private def g11_13 : List Row := g11_13p0 ++ g11_13p1 ++ g11_13p2 ++ g11_13p3
private def g11_17p0 : List Row := [(19,0x408c3bfbffff,[529097,360467,346553,322037,138863]),
  (23,0x140b7f7feaf,[398611,151231,100189]),
  (29,0x1001aa9dffdbf,[276547,73027]),
  (31,0x1401589fffbf,[335063,334853,224597,61343]),
  (37,0x8840bff7af,[192911,128729,87629]),
  (41,0x24100bcfefff,[206917,171427,154543]),
  (43,0x22420eedfaf,[238691,7811]),
  (47,0x3995fbfef,[170941,167449,40639,28081]),
  (53,0x4000147b7fbf,[154621,109441]),
  (59,0x100056072bfaf,[175387,163003,108553,59803]),
  (61,0x1083dffaf,[163223]),
  (67,0x8082fbafaf,[133979,88091,73499])]
private def g11_17p1 : List Row := [(71,0x200a8a3ffaf,[112657,83383,52027]),
  (73,0x100d87ffbf,[137201,84449,81449]),
  (79,0x202f3bfef,[41543,11933]),
  (83,0x2000021dafaf,[91051,66301,15079]),
  (89,0x82affaf,[72073,66277]),
  (97,0x6005ffaf,[51419,41141]),
  (101,0x200000dffaf,[53113,50227]),
  (103,0xd5feaf,[21809,10649]),
  (107,0x805759faf,[69019,67801,47431]),
  (109,0x20040067faf,[75773,67343,37397]),
  (113,0x837ffbf,[79159,54319]),
  (127,0x210003feaf,[66659,30539])]
private def g11_17p2 : List Row := [(131,0x46bffaf,[55213,22717,21877]),
  (137,0x1bffaf,[45289,44329]),
  (139,0x8260ffaf,[53783,44753]),
  (149,0x5f7af,[43417]),
  (151,0x403dfaf,[64067,49643]),
  (157,0x603fdaf,[67901]),
  (163,0x42001afbf,[56489]),
  (167,0x223faf,[53509]),
  (173,0x8804a3fbf,[59971,43591,31081]),
  (179,0x285faf,[56857]),
  (181,0x800000bfaf,[58013,57023]),
  (191,0x20097daf,[41803])]
private def g11_17p3 : List Row := [(193,0x5faf,[41201]),
  (197,0x103baf,[52909]),
  (199,0x30eaf,[45593,40007]),
  (211,0x32baf,[46763])]
private def g11_17 : List Row := g11_17p0 ++ g11_17p1 ++ g11_17p2 ++ g11_17p3
private def g11_19p0 : List Row := [(23,0x4002ef7fe6f,[345497,263357,196517]),
  (29,0x42b1dbfd7f,[165689,157349,57251]),
  (31,0x11167ffb6f,[209749,157669]),
  (37,0xcff6f7ef,[246643,122377]),
  (41,0x20002c27ef6f,[168221,101249]),
  (43,0x44820836df6f,[222283,46567]),
  (47,0x98f3bfff,[146063,58727]),
  (53,0x501031ffff,[160697,71153]),
  (59,0x200401eff6f,[29219]),
  (61,0x2011f0cff7f,[150991,141709]),
  (67,0x10147b6f7f,[133453,97663,82543,18913]),
  (71,0x2bfff6f,[126899,110291,87281])]
private def g11_19p1 : List Row := [(73,0x80001027f77f,[123307,50383]),
  (79,0x217ff6f,[78511,35731,31069]),
  (83,0x135af6f,[91583,51563]),
  (89,0x80426ff7f,[90869,68399]),
  (97,0x40000016ff6f,[64033,25153]),
  (101,0x100071776f,[18041]),
  (103,0x14bff6f,[54727,52963]),
  (107,0x407abf6f,[52727,18353]),
  (109,0x510ff6f,[82141,35059]),
  (113,0x100aff6f,[60017]),
  (127,0x200001d776f,[46147,17083]),
  (131,0x202452df6f,[57899,51431,28961])]
private def g11_19p2 : List Row := [(137,0x24c3f66f,[29333]),
  (139,0x8077e6f,[54499,36241]),
  (149,0x8025e76f,[53021,33899]),
  (151,0x1039f6f,[39619]),
  (157,0x1001ff6f,[40237,32743]),
  (163,0x80904b76f,[]),
  (167,0x3ff6f,[36887,33317]),
  (173,0x100454796f,[30437]),
  (179,0xd3b6f,[42689]),
  (181,0x40015f6f,[52201]),
  (191,0x60076f,[44729]),
  (193,0x2081d6f,[47053,44467])]
private def g11_19p3 : List Row := [(197,0xae6f,[45293]),
  (199,0x376f,[41911]),
  (211,0x16f,[44971,44911])]
private def g11_19 : List Row := g11_19p0 ++ g11_19p1 ++ g11_19p2 ++ g11_19p3
private def g11_23p0 : List Row := [(29,0x21008f677fcef,[222007,192823,95617,64927]),
  (31,0x1001f2ffaff,[209837,126047,43553]),
  (37,0x147ff7ef,[192971,96749,30689]),
  (41,0x200088f6eef,[44287]),
  (43,0xabfdfef,[147659,100979]),
  (47,0x80010afbeff,[126619,84241,5851]),
  (53,0x602f3eef,[145849,29269]),
  (59,0x10300f8feef,[59167,25087]),
  (61,0x88feff,[127277]),
  (67,0x20000007bbeff,[111959,109979,86969]),
  (71,0x105feff,[110587,81013,56827]),
  (73,0x40000ff6ef,[73181,42839])]
private def g11_23p1 : List Row := [(79,0x51b7eef,[98807,46103]),
  (83,0x240c053eef,[77041,46591]),
  (89,0x17beef,[77887]),
  (97,0x800013f6ef,[49019,29459]),
  (101,0x200008121fef,[75337,57907]),
  (103,0x40080240feef,[16841]),
  (107,0x727eef,[68569]),
  (109,0x2020beff,[29537,14057]),
  (113,0x20020beff,[64381,51829]),
  (127,0x9feef,[39071,38579]),
  (131,0x2feef,[38713]),
  (137,0x80107eef,[33721,29719])]
private def g11_23p2 : List Row := [(139,0x402deef,[24923,20807]),
  (149,0x101b6ef,[37543]),
  (151,0x40004daff,[43787]),
  (157,0x20006eef,[42971,31121]),
  (163,0x8082eef,[48281,38711]),
  (167,0xe6ef,[44119,36529]),
  (173,0x4004210eef,[39499]),
  (179,0xdcef,[43933,40357]),
  (181,0x8046ef,[41177,39983]),
  (191,0x34ef,[38287,37003]),
  (193,0x202ef,[38861,38081]),
  (197,0x446f,[39181])]
private def g11_23p3 : List Row := [(199,0x6e,[])]
private def g11_23 : List Row := g11_23p0 ++ g11_23p1 ++ g11_23p2 ++ g11_23p3
private def g11_29p0 : List Row := [(31,0x1028000ebfbff,[143909,111179]),
  (37,0x25870f7ef,[41183,17627]),
  (41,0x12beedef,[64489,21181,7489]),
  (43,0x21006001eddef,[124247]),
  (47,0x16162bdff,[76333,70573,39157]),
  (53,0x110c17def,[71233]),
  (59,0x824447def,[92881]),
  (61,0x185fdef,[73079,65369,24251,21419]),
  (67,0xc1afcef,[80207,28757]),
  (71,0x156fcef,[77359,44269,39439]),
  (73,0x209405f5ef,[32387]),
  (79,0x167fef,[75329,71051])]
private def g11_29p1 : List Row := [(83,0x280926def,[55117,34453,17107]),
  (89,0x80607def,[55669]),
  (97,0x8000007ddef,[14537]),
  (101,0x755ef,[46339,44959]),
  (103,0x401ab9ef,[22973,16217]),
  (107,0x15000083def,[53617,16447]),
  (109,0x573cff,[56261,18041]),
  (113,0x1473dff,[35407,20857]),
  (127,0x8014915ef,[31523,28673]),
  (131,0x413def,[36991,17239]),
  (137,0x16bcef,[37207]),
  (139,0x40002e9ef,[36389])]
private def g11_29p2 : List Row := [(149,0x402055ef,[29761,22429]),
  (151,0x10008ed6f,[29381]),
  (157,0x403231ef,[25157]),
  (163,0x1825ef,[32993]),
  (167,0x14ff,[36973]),
  (173,0x80418ef,[35293]),
  (179,0x5ef,[34981,32671]),
  (181,0x546f,[34331])]
private def g11_29 : List Row := g11_29p0 ++ g11_29p1 ++ g11_29p2
private def g11_31p0 : List Row := [(37,0x83104ff3ff,[145897,142033,96493]),
  (41,0xd156bef,[63221,24581]),
  (43,0x87fdbff,[31183,8167]),
  (47,0x40224c53bef,[118463,86417]),
  (53,0x800827bff,[17783,3233]),
  (59,0x905f9ef,[79319,57059]),
  (61,0x2195bef,[94579,85801]),
  (67,0x80083fbef,[82717]),
  (71,0x2008043bbef,[74609,62471]),
  (73,0xe0fbef,[70627,51157]),
  (79,0xdd7bef,[72229,13789]),
  (83,0x8240c7bef,[69323,47093])]
private def g11_31p1 : List Row := [(89,0xd79ef,[40331,26489]),
  (97,0x35bef,[49627,40597]),
  (101,0x400013b9ef,[12671]),
  (103,0xbffef,[40693,37657]),
  (107,0x48159ff,[28643,14327]),
  (109,0xc045bef,[32479]),
  (113,0x804fbef,[41807,28187]),
  (127,0x2140f9ef,[43237,19477]),
  (131,0x409bef,[17579]),
  (137,0x11c3bef,[26687]),
  (139,0x409aff,[26569]),
  (149,0x2f3ef,[30971,30539])]
private def g11_31p2 : List Row := [(151,0x1001fef,[32611,29749]),
  (157,0x201aef,[34057,28393]),
  (163,0x332ef,[31153,26977]),
  (167,0x419ef,[33287,27983]),
  (173,0x8aef,[33203]),
  (179,0x2af,[32189])]
private def g11_31 : List Row := g11_31p0 ++ g11_31p1 ++ g11_31p2
private def g11_37p0 : List Row := [(41,0x5040c26f7ef,[118397,85223]),
  (43,0x15b57ff,[66889,60649]),
  (47,0x202048fd7ef,[54641,53861,51539,13691]),
  (53,0x10049e77ef,[40301,27239]),
  (59,0x45100f5ef,[82283,64403,26183]),
  (61,0x69b7ef,[37987,30397]),
  (67,0x4820fe7ef,[66931,49771]),
  (71,0x20400023f7ef,[16067]),
  (73,0xbb7ef,[28411,23509]),
  (79,0x8828bb7ef,[60223,23563]),
  (83,0x210e97ef,[44579,14411,10601]),
  (89,0x8f7ef,[10433])]
private def g11_37p1 : List Row := [(97,0x100000400e7ef,[41641,30439]),
  (101,0x400009f6bf,[34277,25847]),
  (103,0x8000052e7ef,[21349]),
  (107,0x400004317ef,[41651,28001]),
  (109,0x416a3ef,[31543,25057]),
  (113,0x5b7ef,[20231,14771]),
  (127,0xd76ef,[36919,24691]),
  (131,0xa467ef,[17183]),
  (137,0x4637af,[19391]),
  (139,0x410077ef,[26113,21943]),
  (149,0x20000a064ef,[22817]),
  (151,0xb76f,[28387])]
private def g11_37p2 : List Row := [(157,0x113cf,[28111]),
  (163,0x85ef,[28459,26839]),
  (167,0x318f,[28061])]
private def g11_37 : List Row := g11_37p0 ++ g11_37p1 ++ g11_37p2
private def g11_41p0 : List Row := [(43,0x1acfef,[95177]),
  (47,0x843faeef,[93307,25537]),
  (53,0x80156fef,[66667,6607]),
  (59,0x13046fef,[47119,11659]),
  (61,0x804c04bef,[50129,7799]),
  (67,0x8000140efef,[36893,24083]),
  (71,0x40042efef,[24121]),
  (73,0x106cfff,[33503,8093]),
  (79,0x8180ffef,[35951,19991]),
  (83,0x1000000206eef,[21253]),
  (89,0x200100020fef,[33961,14851]),
  (97,0x10000028fff,[35267,31973])]
private def g11_41p1 : List Row := [(101,0x4084067ef,[14821]),
  (103,0x1190fef,[41927,25643]),
  (107,0x120bff,[27583,24547]),
  (109,0x1abef,[35951,12239]),
  (113,0x20847ef,[36973,30313]),
  (127,0x12fef,[24197,22637]),
  (131,0x1400fef,[28051,25621]),
  (137,0x1287ef,[25357,23827]),
  (139,0x8186ff,[29639,27899]),
  (149,0x8006ef,[26599,26449]),
  (151,0xab6f,[23159]),
  (157,0x49ef,[25523,25013])]
private def g11_41p2 : List Row := [(163,0xee,[26813])]
private def g11_41 : List Row := g11_41p0 ++ g11_41p1 ++ g11_41p2
private def g11_43p0 : List Row := [(47,0x2010439fef,[36209,27641,18749]),
  (53,0x1200b1fef,[68531,21809]),
  (59,0x10044029def,[32423,17897]),
  (61,0x898cfef,[36697]),
  (67,0x10008091cfef,[7459]),
  (71,0x10008029fff,[45497,28877]),
  (73,0xc357ef,[52909]),
  (79,0x8000134fef,[42127,19273]),
  (83,0x148def,[46511,9749]),
  (89,0x5fef,[32933,24023]),
  (97,0x948fef,[27499,19081]),
  (101,0x8000444def,[11087])]
private def g11_43p1 : List Row := [(103,0x8000011cdef,[36991]),
  (107,0x80005dff,[35729,25811]),
  (109,0x24447ff,[32803,23557]),
  (113,0xa0fef,[28631,24929]),
  (127,0x44def,[30829,20911]),
  (131,0x20fef,[25157,24797,18077]),
  (137,0x21fef,[24119,23711]),
  (139,0x10def,[21283,19753]),
  (149,0x40801ef,[27413]),
  (151,0x20076f,[26077]),
  (157,0x40004cf,[26029,25549])]
private def g11_43 : List Row := g11_43p0 ++ g11_43p1
private def g11_47p0 : List Row := [(53,0x2133fef,[51841,39679,26269]),
  (59,0xd05cbfef,[61063,53467,48043]),
  (61,0x1000000217fef,[58367,51377]),
  (67,0x2bbfef,[36389,20639]),
  (71,0x86c19aff,[44917,24877]),
  (73,0x103093def,[51941]),
  (79,0x1001bfef,[23453,18287]),
  (83,0x60102fef,[27259]),
  (89,0xbaeef,[40723,10627]),
  (97,0x599aef,[14711]),
  (101,0x183fef,[18307,11593]),
  (103,0x61fef,[23339])]
private def g11_47p1 : List Row := [(107,0x200081fff,[34369,28999]),
  (109,0x1a513ef,[12773]),
  (113,0x79aef,[27271,23761]),
  (127,0x2139ef,[23189,17429]),
  (131,0x1491ef,[26653,17683]),
  (137,0x81eef,[24841,19039]),
  (139,0x202cef,[25607]),
  (149,0x4ef,[25147,23707]),
  (151,0x20006ef,[23393])]
private def g11_47 : List Row := g11_47p0 ++ g11_47p1
private def g11_53p0 : List Row := [(59,0x1040c7fef,[51757,50503,13303]),
  (61,0x800053bef,[31727]),
  (67,0x1010136fef,[33149,25481]),
  (71,0x26fef,[33667,19447]),
  (73,0x177ef,[28349]),
  (79,0x100a77ef,[39383]),
  (83,0x100000867ef,[36529]),
  (89,0x3fff,[37957,31363]),
  (97,0x415fef,[35201,17099]),
  (101,0x2037ef,[18247,16477]),
  (103,0x111fdf,[31631,18539]),
  (107,0x3bef,[19051,17431])]
private def g11_53p1 : List Row := [(109,0x400017ff,[24677,13493]),
  (113,0x100001bef,[27619,13189]),
  (127,0x944ef,[]),
  (131,0x117cf,[19207,17923,17377]),
  (137,0x25ef,[22801,21961]),
  (139,0x312ef,[23567]),
  (149,0x5ce,[])]
private def g11_53 : List Row := g11_53p0 ++ g11_53p1
private def g11_59p0 : List Row := [(61,0x400008fbef,[50051,20771]),
  (67,0x406fef,[37217,17093,13037]),
  (71,0x200040100afff,[27541,11731]),
  (73,0x476ef,[26357,14513]),
  (79,0x400c9fef,[28871,23399]),
  (83,0x10000900e9ef,[22303]),
  (89,0x148def,[30109,27451]),
  (97,0x26fef,[25013,16937]),
  (101,0x200001047ef,[11671]),
  (103,0x202269ef,[23087]),
  (107,0x104bff,[19717,15193]),
  (109,0x71ff,[19781,13709])]
private def g11_59p1 : List Row := [(113,0x800097ef,[24457,22273]),
  (127,0x90ff,[19787]),
  (131,0x100040fef,[17809]),
  (137,0x84014af,[22237]),
  (139,0x21ef,[20771,20099])]
private def g11_59 : List Row := g11_59p0 ++ g11_59p1
private def g11_61p0 : List Row := [(67,0x800017fef,[37327,9967]),
  (71,0x104afef,[37931,19841]),
  (73,0x200040bfff,[18307,15313]),
  (79,0x48042bff,[32401,30439]),
  (83,0x40fff,[32447,7043]),
  (89,0x106eef,[18251]),
  (97,0xc9ef,[13477,12793,10663]),
  (101,0x20adef,[26489,12539]),
  (103,0x406bef,[]),
  (107,0x133ef,[24533]),
  (109,0x73ef,[22279,20011]),
  (113,0x10006bef,[23393])]
private def g11_61p1 : List Row := [(127,0x2aef,[18247]),
  (131,0x8087ee,[22079,19259]),
  (137,0x14ef,[21017,20513]),
  (139,0x80000ef,[21169,19531])]
private def g11_61 : List Row := g11_61p0 ++ g11_61p1
private def g11_67p0 : List Row := [(71,0x4080bfef,[23003]),
  (73,0x200157ef,[29209,16021]),
  (79,0x10039faf,[32503,31567]),
  (83,0x10000092dff,[9371]),
  (89,0x410025eef,[24233]),
  (97,0x20efef,[16411,13291]),
  (101,0x22fbf,[24023,14153]),
  (103,0x140cfaf,[16519]),
  (107,0x10000400026ef,[11621]),
  (109,0x2a6ef,[21613,18127]),
  (113,0x28eef,[17039]),
  (127,0x1cef,[])]
private def g11_67p1 : List Row := [(131,0x200000274f,[20327]),
  (137,0x200af,[19511,19349]),
  (139,0x82e,[19522,19423])]
private def g11_67 : List Row := g11_67p0 ++ g11_67p1
private def g11_71 : List Row := [(73,0x141eaef,[20963,6053]),
  (79,0x3b7ff,[30011,20381]),
  (83,0x22a7ef,[23623,10993]),
  (89,0x20000075ff,[20989,9271]),
  (97,0x44fef,[18623,17387]),
  (101,0xc7ff,[19309]),
  (103,0x77aaf,[21383]),
  (107,0x41fef,[23923,11467]),
  (109,0x30bef,[22271,14519]),
  (113,0xa77ef,[18043,12973]),
  (127,0x14ef,[19217,17963]),
  (131,0x5ef,[17869,17671])]
private def g11_73 : List Row := [(79,0x171ef,[19837,16693]),
  (83,0x2000086bef,[23081]),
  (89,0x237ef,[25733,19853]),
  (97,0xa7ef,[12511]),
  (101,0xd5ef,[17957,10403]),
  (103,0x41a2ef,[21319,18859]),
  (107,0x16ff,[17681,17489]),
  (109,0x2054ef,[21367]),
  (113,0x836ef,[14381]),
  (127,0x22ef,[18541]),
  (131,0x1ef,[18407,17837])]
private def g11_79 : List Row := [(83,0x12dff,[15263]),
  (89,0x57ef,[16259,13529]),
  (97,0x3fcf,[20443,18787]),
  (101,0x4245ef,[19949,11759]),
  (103,0x22fef,[21313,18787]),
  (107,0x21cef,[19667]),
  (109,0x209ef,[19699,13771]),
  (113,0x5aef,[15563]),
  (127,0x436f,[16837,16417]),
  (131,0x10ce,[17519,17219])]
private def g11_83 : List Row := [(89,0x20def,[]),
  (97,0x1045ef,[21221,12161]),
  (101,0x22faf,[17473]),
  (103,0x1088276f,[12821,11579]),
  (107,0x100fef,[15739]),
  (109,0x2def,[16973]),
  (113,0x20c1ef,[17449,16351]),
  (127,0xef,[17111,16379])]
private def g11_89 : List Row := [(97,0x4bef,[15677]),
  (101,0x261ef,[18379]),
  (103,0x55ef,[14543,13217]),
  (107,0x476f,[17317,16903]),
  (109,0x815ef,[16229]),
  (113,0x285ef,[17653])]
private def g11_97 : List Row := [(101,0x286ef,[16433,11027]),
  (103,0x862ef,[15229]),
  (107,0x8000005ef,[15461]),
  (109,0x4801ef,[16567]),
  (113,0x76f,[16301,15389])]
private def g11_101 : List Row := [(103,0x10faf,[15017,14333]),
  (107,0x3ef,[12823,12127]),
  (109,0x8dee,[14069,13781]),
  (113,0x3ff,[])]
private def g11_103 : List Row := [(107,0x19ef,[15671,14831,14489]),
  (109,0x8eef,[14377]),
  (113,0x6a3f,[12941])]
private def g11_107 : List Row := [(109,0x4ef,[15233,13217]),
  (113,0x240ef,[14281])]
private def g11_109 : List Row := [(113,0x8ef,[14543,13043])]
private def g13_17p0 : List Row := [(19,0x4001dfffff1f,[453451,387259,166519,130681]),
  (23,0x1000396fffe9f,[351383,117083,1943]),
  (29,0x7effffbf,[270449,200099,68909]),
  (31,0x45f7ffdf,[236059,164149,152941]),
  (37,0x140128ff79f,[105793,56443]),
  (41,0x1c397efbf,[213041,153191,89351]),
  (43,0x612fdf9f,[165307,10987]),
  (47,0x22fbfb79f,[57767,33827]),
  (53,0x8040835d6f9f,[117233,41357]),
  (59,0x85eff9f,[132431,36209]),
  (61,0x8591ff9f,[147229,122461]),
  (67,0x24010a81ff9f,[93913,15373])]
private def g13_17p1 : List Row := [(71,0x14205ff9f,[35639,7211]),
  (73,0x48907379f,[47617]),
  (79,0x300208047f9f,[105319,84319,62269]),
  (83,0x28a7f9f,[63143]),
  (89,0x563dfff,[82169,34121]),
  (97,0x50ffbf,[93007,62233]),
  (101,0x42f7bf,[64529]),
  (103,0x4001c65f9f,[87793,47407,19183]),
  (107,0x2000f1f9f,[72647,66683]),
  (109,0x441f7df,[35179,21739]),
  (113,0x10bff9f,[65027,48743]),
  (127,0xc00347f9f,[18043])]
private def g13_17p2 : List Row := [(131,0x1006d79f,[48779,43889,25409]),
  (137,0x804233f9f,[29663]),
  (139,0x9043bf9f,[49369,40771]),
  (149,0x8000003d79f,[29159,25799]),
  (151,0x115f9f,[49471,25909]),
  (157,0x1fd9f,[54907,40897]),
  (163,0x10ff9f,[42583,36373]),
  (167,0x200082d79f,[52853]),
  (173,0x100d79f,[48863,36587]),
  (179,0x482f9f,[36761]),
  (181,0x426b9f,[45979]),
  (191,0x405d1f,[47231,42071])]
private def g13_17p3 : List Row := [(193,0x20479f,[39253]),
  (197,0xa39f,[39887]),
  (199,0x139f,[44281,43249])]
private def g13_17 : List Row := g13_17p0 ++ g13_17p1 ++ g13_17p2 ++ g13_17p3
private def g13_19p0 : List Row := [(23,0x1107fffe7f,[181561,76339]),
  (29,0x400806affdff,[75937,53167]),
  (31,0x1302585ffb5f,[228227,65537]),
  (37,0x80200f9f75f,[95981,30599]),
  (41,0x44800099ef5f,[144037,140353]),
  (43,0x2020a206fcf5f,[55091,26819,20771]),
  (47,0x3fbff5f,[131809,128581,30049]),
  (53,0x10057cff5f,[62311,24691]),
  (59,0x4c44c4ffdf,[68683,11497]),
  (61,0x175ff5f,[76943,59657]),
  (67,0xb05ff7f,[44909,12119]),
  (71,0x400c3ff5f,[103177,96433,80137])]
private def g13_19p1 : List Row := [(73,0x400e7f75f,[70229,12941]),
  (79,0x20800104ff5f,[28253,17627]),
  (83,0x1cb96f5f,[78511,69331]),
  (89,0x600a7f5f,[73603,17377]),
  (97,0x2043af5f,[55439,32009,27089]),
  (101,0x8bef1f,[44917]),
  (103,0x481dff5f,[62081,46961]),
  (107,0x389ef5f,[67981,61021]),
  (109,0x3f75f,[58403,50033,43943]),
  (113,0x400baf7f,[52579]),
  (127,0x73ff1f,[61601,27479]),
  (131,0xa4d75f,[59713,46513])]
private def g13_19p2 : List Row := [(137,0x48261e75f,[58291,54391]),
  (139,0x1c9f5f,[25997,20453]),
  (149,0xaf75f,[37657,26797]),
  (151,0x100000ccf5f,[41603,27017]),
  (157,0x81126b1f,[36251,31121,26969]),
  (163,0x826f5f,[49529,39881]),
  (167,0x9af5f,[48271,31051,29599]),
  (173,0x1575f,[42859,41149,35971]),
  (179,0x424ab1f,[44503,39013]),
  (181,0x16e5f,[41807,40673]),
  (191,0x275f,[41113,38257]),
  (193,0x4635e,[39659])]
private def g13_19p3 : List Row := [(197,0xb5f,[40639]),
  (199,0xa5f,[39863])]
private def g13_19 : List Row := g13_19p0 ++ g13_19p1 ++ g13_19p2 ++ g13_19p3
private def g13_23p0 : List Row := [(29,0x201014f6fcdf,[104249,68771]),
  (31,0xd77faff,[187741,99439,74251]),
  (37,0x2011bf6df,[132163,79567,22753,16483]),
  (41,0x80018432eedf,[117119,95279]),
  (43,0x200209fdedf,[83947,74413]),
  (47,0x1007bedf,[142277,98057]),
  (53,0x42ae7edf,[98717,91937,42173]),
  (59,0x41ebddf,[43499,43409]),
  (61,0x2b57eff,[107689,30181]),
  (67,0x3afedf,[41263]),
  (71,0x497dedf,[38279,38069]),
  (73,0x100450716df,[44503,20203])]
private def g13_23p1 : List Row := [(79,0x200008e7edf,[46591]),
  (83,0x1008004052edf,[38693]),
  (89,0x214a9edf,[71129,47111]),
  (97,0xa176df,[59497,34687]),
  (101,0x80033eedf,[16781,13241]),
  (103,0x800004fedf,[40903,33097]),
  (107,0x2421edf,[26633,14453]),
  (109,0x812dedf,[14929]),
  (113,0xa7cdf,[20123,14243]),
  (127,0x796df,[42853,41257]),
  (131,0x40723edf,[42149,25811]),
  (137,0x1fedf,[39227,31883])]
private def g13_23p2 : List Row := [(139,0x80218edf,[32089,25999]),
  (149,0x1001edf,[41999,30449]),
  (151,0x1e2df,[37231,32359]),
  (157,0x30101adf,[27043]),
  (163,0x8826acf,[33463,27103]),
  (167,0x136df,[29927]),
  (173,0x906df,[36863,31847]),
  (179,0x800adf,[36881]),
  (181,0x100000000acf,[35809,35149])]
private def g13_23 : List Row := g13_23p0 ++ g13_23p1 ++ g13_23p2
private def g13_29p0 : List Row := [(31,0x112cf9df,[141247,112603,60253]),
  (37,0x11076f5ff,[117031,112789,75781]),
  (41,0x30fbefdf,[101093,25463]),
  (43,0xc03fbddf,[120301,28909]),
  (47,0x8776bddf,[46001,21599]),
  (53,0xa3c7ddf,[49829,38429]),
  (59,0x401507ddf,[87347]),
  (61,0xb8b9ff,[53887]),
  (67,0x4000801f5df,[59209,20569]),
  (71,0x2421dddf,[46133]),
  (73,0x10403f5ff,[66229,40429]),
  (79,0x80000c3ddf,[53623,48613])]
private def g13_29p1 : List Row := [(83,0x1c07addf,[63221]),
  (89,0x25003dff,[38453,33107]),
  (97,0x214fddf,[44809,16249]),
  (101,0x8a3ddf,[51137,35597,22397]),
  (103,0x1883ddf,[22051]),
  (107,0x8000030dff,[39581,35159]),
  (109,0x208839df,[48613,42013]),
  (113,0x9242ddf,[44381]),
  (127,0x100a1ddf,[30031,24421]),
  (131,0x80d5df,[39953,32783]),
  (137,0x407cdf,[33899]),
  (139,0x113ddf,[29947,22093])]
private def g13_29p2 : List Row := [(149,0x101185df,[25793,23357]),
  (151,0x100039df,[34807,32563]),
  (157,0x19df,[32911,27799]),
  (163,0xa8df,[30301,27781]),
  (167,0x51df,[29789,28979]),
  (173,0x95e,[30629])]
private def g13_29 : List Row := g13_29p0 ++ g13_29p1 ++ g13_29p2
private def g13_31p0 : List Row := [(37,0x1002df3ff,[129809,10679,10019]),
  (41,0x80040035ebdf,[98797]),
  (43,0x208f3dbff,[106871,60029]),
  (47,0x10840045b1bdf,[81541,25261]),
  (53,0x20277bdf,[87739,5251]),
  (59,0x8002fbff,[71707,25807]),
  (61,0x60fbff,[77117,74093]),
  (67,0x10081dbdf,[48689,41141]),
  (71,0xc2fbdf,[39757,36523]),
  (73,0x8c173df,[57041,31181]),
  (79,0x10008983adf,[44087]),
  (83,0x22004ebdf,[35419])]
private def g13_31p1 : List Row := [(89,0x1a79df,[53857]),
  (97,0x123bdf,[35831,20849]),
  (101,0x800017bdf,[25717,16057]),
  (103,0x161bdf,[42419,40379]),
  (107,0x800179df,[40471,29611]),
  (109,0xc000048433df,[26357]),
  (113,0x8f3df,[28429]),
  (127,0x4002bdf,[35879,17291]),
  (131,0x420081bdf,[20173]),
  (137,0x7bde,[35011,33709]),
  (139,0x400003bdf,[35507,21017]),
  (149,0xa3df,[32797,27913])]
private def g13_31p2 : List Row := [(151,0x884b5f,[32537,30983]),
  (157,0x103df,[]),
  (163,0x2009de,[26819]),
  (167,0x1df,[28621])]
private def g13_31 : List Row := g13_31p0 ++ g13_31p1 ++ g13_31p2
private def g13_37p0 : List Row := [(41,0x23fe7df,[15289]),
  (43,0xc00101257df,[89603,14537]),
  (47,0x20001104b7df,[40903,29737]),
  (53,0x2177df,[77983,61813]),
  (59,0xa077ff,[66301,26161]),
  (61,0x101011f3df,[5429]),
  (67,0x32d7df,[56237,47507,12323]),
  (71,0x800043a7df,[42409,32311]),
  (73,0x404b75f,[43523,19247]),
  (79,0x100077ff,[22811,22769]),
  (83,0x22e7ff,[32797,27997]),
  (89,0x4020a7df,[12769])]
private def g13_37p1 : List Row := [(97,0x4275df,[37097,26357]),
  (101,0x40003e6df,[36229]),
  (103,0x2177df,[17033,13007]),
  (107,0x2000000525df,[26347]),
  (109,0x20c3df,[36629,18059]),
  (113,0xe56df,[30253]),
  (127,0x77df,[26813]),
  (131,0xc43df,[24151,19051]),
  (137,0x5c2df,[26827,22867]),
  (139,0xc30ff,[24851,23591]),
  (149,0x43df,[23971]),
  (151,0x75f,[26759,23231])]
private def g13_37p2 : List Row := [(157,0x1df,[26063,25853])]
private def g13_37 : List Row := g13_37p0 ++ g13_37p1 ++ g13_37p2
private def g13_41p0 : List Row := [(43,0x80518cfdf,[48871]),
  (47,0x104198fdf,[49451,22109]),
  (53,0x2030fdf,[56669,43859]),
  (59,0x2418efff,[10247,8447]),
  (61,0x38a7df,[25777]),
  (67,0x636fdf,[49081]),
  (71,0x40eddf,[14387]),
  (73,0x80000347df,[45589,10069]),
  (79,0x6fdf,[40363,11257]),
  (83,0x114fdf,[30581,18539]),
  (89,0x10004fff,[20963,20093]),
  (97,0xafdf,[26221,20599])]
private def g13_41p1 : List Row := [(101,0x80147df,[22487]),
  (103,0x200e3df,[33571,31279]),
  (107,0x3007df,[29549,13589]),
  (109,0x108fdf,[22003,13267]),
  (113,0xeedf,[29339,13199]),
  (127,0x100011006b5f,[23629]),
  (131,0x2007df,[25877,18863]),
  (137,0x249df,[20561]),
  (139,0x24bdf,[23857,21517]),
  (149,0x100002df,[23417]),
  (151,0x1df,[23587,23167])]
private def g13_41 : List Row := g13_41p0 ++ g13_41p1
private def g13_43p0 : List Row := [(47,0x2000102b9fdf,[42457,23557]),
  (53,0x20020291fdf,[44833,20473]),
  (59,0x1006189fff,[50971,41491,28921]),
  (61,0x100584fff,[33749,7991]),
  (67,0x100bcd9f,[37673,30047]),
  (71,0x13dfdf,[8161,6991]),
  (73,0x757df,[28967,18617]),
  (79,0x55bdf,[12599]),
  (83,0x2fc7df,[18127,16417]),
  (89,0x605f9f,[38641]),
  (97,0x5fdf,[15077]),
  (101,0x10410fdf,[33769,14389])]
private def g13_43p1 : List Row := [(103,0x8021b9f,[30983,29213]),
  (107,0x8001028edf,[18577]),
  (109,0x2001cfdf,[31979,28229]),
  (113,0x2000040008bdf,[28717,21577]),
  (127,0x800015d9f,[25943,21377]),
  (131,0x20cadf,[22969,22801]),
  (137,0x44b9f,[21097,19207]),
  (139,0x2000000103df,[24971]),
  (149,0x10000419e,[23761,23719]),
  (151,0x2109f,[22889])]
private def g13_43 : List Row := g13_43p0 ++ g13_43p1
private def g13_47p0 : List Row := [(53,0x993fdf,[51473,33947,33203]),
  (59,0x40200bfdf,[38219,7451]),
  (61,0x20218abdf,[24631]),
  (67,0x202013fdf,[25183]),
  (71,0x2800bfdf,[43499]),
  (73,0x80400bfdf,[43777,19687]),
  (79,0x4443edf,[31459,25321,19279]),
  (83,0x80000001afdf,[36497,23603,19403,17657]),
  (89,0x10029bf9f,[22529,9491]),
  (97,0xc37df,[21157]),
  (101,0x20200063f9f,[28661,25511]),
  (103,0x219e9f,[21013,11023])]
private def g13_47p1 : List Row := [(107,0x20000001fdf,[19667]),
  (109,0x58bdf,[26539,19531]),
  (113,0x40009b5f,[18617]),
  (127,0x407df,[25033,16837]),
  (131,0x1406df,[19619]),
  (137,0x8a49f,[22817,22493]),
  (139,0x12a5f,[23509])]
private def g13_47 : List Row := g13_47p0 ++ g13_47p1
private def g13_53p0 : List Row := [(59,0x20404c4fdf,[45929,14921]),
  (61,0x805fff,[27799,11041]),
  (67,0x12441579f,[20023,8167]),
  (71,0x107fdf,[38351,19739]),
  (73,0x1814fdf,[32797]),
  (79,0x94fdf,[11899]),
  (83,0x6f9f,[29927,26903]),
  (89,0x45fdf,[22199,14039]),
  (97,0x111ddf,[25243,19177]),
  (101,0x3fdf,[26219,12371]),
  (103,0x401fff,[25243,13687]),
  (107,0x258df,[15287])]
private def g13_53p1 : List Row := [(109,0x800005bcf,[19729]),
  (113,0x40fdf,[21167]),
  (127,0x7df,[19543]),
  (131,0x143df,[19889,19469]),
  (137,0x179f,[20837,20663]),
  (139,0x100000de,[20554,19546])]
private def g13_53 : List Row := g13_53p0 ++ g13_53p1
private def g13_59p0 : List Row := [(61,0x90879df,[35713,19753]),
  (67,0x100004203bdf,[26041,18859]),
  (71,0x8000002fdf,[30683]),
  (73,0xc825df,[27961,13411]),
  (79,0x24625ff,[31063,14533,7603]),
  (83,0x10e9df,[29501,20921,10601]),
  (89,0x1000049f9f,[16427,9047]),
  (97,0x55df,[24799]),
  (101,0x24c5df,[22403,13793]),
  (103,0x10000005ddf,[20641]),
  (107,0x22ddf,[15149]),
  (109,0x281df,[22087,17467])]
private def g13_59p1 : List Row := [(113,0x20002005c5f,[18209]),
  (127,0x1d9f,[18061,17299]),
  (131,0x455e,[18878,17552]),
  (137,0x20001f,[18869])]
private def g13_59 : List Row := g13_59p0 ++ g13_59p1
private def g13_61p0 : List Row := [(67,0x4005fdf,[13619]),
  (71,0x803fdf,[33853]),
  (73,0x8cfdf,[8699]),
  (79,0x10013aff,[17483,17207]),
  (83,0x423df,[24421,20221]),
  (89,0x41027df,[27583]),
  (97,0x9a3df,[14549,10331]),
  (101,0x55ff,[14293,10723]),
  (103,0x6ddf,[14621,12239]),
  (107,0x20485df,[15541,11719]),
  (109,0x823df,[13997]),
  (113,0x891df,[18229,14659])]
private def g13_61p1 : List Row := [(127,0x2ade,[18869,18419]),
  (131,0x1df,[18637,18247])]
private def g13_61 : List Row := g13_61p0 ++ g13_61p1
private def g13_67p0 : List Row := [(71,0x208012edf,[29809]),
  (73,0xf5df,[24767,12707]),
  (79,0x7ddf,[9929]),
  (83,0x8202fdf,[10753]),
  (89,0x200203fcf,[23269,23041]),
  (97,0x29cdf,[13553]),
  (101,0x891d9f,[19279]),
  (103,0x200081ddf,[21737]),
  (107,0x14d5f,[11857]),
  (109,0x23df,[15809,14951]),
  (113,0x47df,[17713,12907]),
  (127,0x439f,[16763])]
private def g13_67p1 : List Row := [(131,0x104f,[17509])]
private def g13_67 : List Row := g13_67p0 ++ g13_67p1
private def g13_71 : List Row := [(73,0x11fdf,[23041,11299]),
  (79,0x1abdf,[22987]),
  (83,0x11fdf,[24119,12011]),
  (89,0x3bdf,[22577,19457]),
  (97,0x3266df,[22009,17011]),
  (101,0x40ddf,[19223,17987]),
  (103,0x800106df,[16669,13171]),
  (107,0x27df,[18779,13019]),
  (109,0x800000085df,[17377]),
  (113,0x425df,[17669,13469]),
  (127,0x10257,[16651])]
private def g13_73 : List Row := [(79,0x400041675f,[13469]),
  (83,0x10001fdf,[21433,8893]),
  (89,0x400081d5f,[22711,16981]),
  (97,0x223df,[15263]),
  (101,0x2000095df,[15349]),
  (103,0x17df,[20093,13397]),
  (107,0x1bde,[14512]),
  (109,0x509df,[17669]),
  (113,0x165f,[14863,13603]),
  (127,0xde,[16472])]
private def g13_79 : List Row := [(83,0x407df,[16039]),
  (89,0x10005edf,[14893,13507]),
  (97,0x8ddf,[]),
  (101,0x800077f,[12343]),
  (103,0x4cdf,[16781,11789]),
  (107,0x27df,[17029,13831]),
  (109,0x27df,[17447,13487]),
  (113,0x402df,[15781,14209])]
private def g13_83 : List Row := [(89,0x3fdf,[14759]),
  (97,0x10fdf,[13417]),
  (101,0x100000080cff,[14741,13121]),
  (103,0xfdf,[14797]),
  (107,0x105de,[12797,12497]),
  (109,0x83cf,[13519]),
  (113,0x325f,[13757,13397])]
private def g13_89 : List Row := [(97,0xbdf,[16729,13159]),
  (101,0x40000002599f,[10337]),
  (103,0xddf,[16729,10891]),
  (107,0xcdf,[15551,14981]),
  (109,0x12df,[]),
  (113,0xc15f,[13721])]
private def g13_97 : List Row := [(101,0x665f,[14299]),
  (103,0x5df,[14843,13667]),
  (107,0x4df,[]),
  (109,0x1df,[]),
  (113,0x415f,[13423])]
private def g13_101 : List Row := [(103,0x1859f,[13219]),
  (107,0x815f,[12989,11729]),
  (109,0x95f,[13567,12457]),
  (113,0x15f,[12839])]
private def g13_103 : List Row := [(107,0x8df,[13477,13273]),
  (109,0x225f,[11981]),
  (113,0x41f,[12973])]
private def g13_107 : List Row := [(109,0x35e,[])]
private def g17_19p0 : List Row := [(23,0x20025bfff3f,[93221,64019,52931]),
  (29,0x1420e77fd7f,[185243,111533,48953]),
  (31,0x4900fdfb7f,[182797,22567]),
  (37,0x4020203a77bf,[138709,25489]),
  (41,0x8008fbefbf,[122477,88973]),
  (43,0x2000102d7df3f,[74419,44389]),
  (47,0x38fbe3f,[66041,61871]),
  (53,0x2110077f3f,[112331,108851]),
  (59,0x200a7f3f,[103913]),
  (61,0x20357f3f,[89533,54673,49993]),
  (67,0x1bdf3f,[91009,20731]),
  (71,0x8000023bf3f,[86297,22877])]
private def g17_19p1 : List Row := [(73,0x6e777f,[74101,42769]),
  (79,0x20084bf3f,[76693,17803]),
  (83,0x20096f3f,[39581]),
  (89,0x40683f3f,[31547,29273]),
  (97,0x1bf3f,[40039,26641]),
  (101,0x200030d53f,[39227,31013]),
  (103,0x4ef3f,[55879,48859]),
  (107,0x5f073f,[52721,24161]),
  (109,0x20201df3f,[32257]),
  (113,0x40051377f,[46769,23459]),
  (127,0x481f7f,[48469,37321]),
  (131,0x8013fbf,[46577,21587])]
private def g17_19p2 : List Row := [(137,0x2024ae3f,[36269,27161,26699,18911]),
  (139,0x1f7bf,[41347,25147]),
  (149,0x20020008373f,[24413]),
  (151,0x10573f,[23347,23167]),
  (157,0x1421f3f,[31429]),
  (163,0x2000f3f,[32491]),
  (167,0x100001f3f,[32861,29111]),
  (173,0x8000006053f,[35579]),
  (179,0xd3f,[]),
  (181,0x63f,[33547,33403])]
private def g17_19 : List Row := g17_19p0 ++ g17_19p1 ++ g17_19p2
private def g17_23p0 : List Row := [(29,0xa29dffcbf,[143029,50839]),
  (31,0x120080dfabf,[135101,1061]),
  (37,0x657f6ff,[99377,69257]),
  (41,0x21dceebf,[121711,78229]),
  (43,0x10015b9debf,[98537,4157]),
  (47,0x80002016bfbf,[105253,99247]),
  (53,0x1677ebf,[80653,37987]),
  (59,0x2000448febf,[11929,5791]),
  (61,0x40b10f6bf,[62399,62189]),
  (67,0x1008137ebf,[43763]),
  (71,0x80082bebf,[65119]),
  (73,0x4087f4bf,[20477,19037])]
private def g17_23p1 : List Row := [(79,0x4008bebf,[56759,20411]),
  (83,0x8011dcebf,[33013,13903]),
  (89,0x100016debf,[46561]),
  (97,0x277ebf,[34367,17747]),
  (101,0x84bebf,[39211,37879]),
  (103,0x45bebf,[46817,26987]),
  (107,0x8000221ebf,[29917,25483,20803]),
  (109,0x80008dfbf,[28829,25241]),
  (113,0x8bebf,[28297,24883]),
  (127,0x40286bf,[33827]),
  (131,0x2039ebf,[29299]),
  (137,0x10282eaf,[28537,19207])]
private def g17_23p2 : List Row := [(139,0x8001ebf,[34031,19751]),
  (149,0x226bf,[31219,28381]),
  (151,0x33abf,[24419]),
  (157,0xa02143f,[29327,27017]),
  (163,0x4022bf,[30383,27653]),
  (167,0x108bf,[30493,27913])]
private def g17_23 : List Row := g17_23p0 ++ g17_23p1 ++ g17_23p2
private def g17_29p0 : List Row := [(31,0x20a8ef9bf,[118007,62717]),
  (37,0xe7fe5bf,[64979,61211]),
  (41,0x226cefff,[57583,6493]),
  (43,0x1015053ddbf,[82421,65789,35909]),
  (47,0x37bdbf,[82051,36031]),
  (53,0x800000766dbf,[25009,23581]),
  (59,0x2000046edbf,[38287]),
  (61,0x2a5bdbf,[62507,7253]),
  (67,0x5a7dbf,[49601,22739]),
  (71,0x2a17dbf,[54127,44497]),
  (73,0x44082f5bf,[46181,15299]),
  (79,0x1000093dbf,[16637,14213])]
private def g17_29p1 : List Row := [(83,0x12aadbf,[45259,29131]),
  (89,0x44c2dbf,[35107,30223,14263]),
  (97,0x41cdbf,[35921,11351]),
  (101,0x800d9bf,[38263]),
  (103,0x57dbf,[31721,31061]),
  (107,0x401039bf,[25171,24391]),
  (109,0x1049dff,[33113,15137]),
  (113,0x2f9bf,[20011,18301]),
  (127,0x7dbf,[17741]),
  (131,0x9047bf,[26833,25393]),
  (137,0x42cbf,[26281,18871]),
  (139,0x80055bf,[28967])]
private def g17_29p2 : List Row := [(149,0x811bf,[25807]),
  (151,0x11bf,[26057,24953]),
  (157,0x283f,[25211])]
private def g17_29 : List Row := g17_29p0 ++ g17_29p1 ++ g17_29p2
private def g17_31p0 : List Row := [(37,0x247f3bf,[100039,58171,12919]),
  (41,0x4a195bbf,[8147,5123]),
  (43,0x817ddfbf,[37759,33259,6199]),
  (47,0x1e79bbf,[68249,34901]),
  (53,0x20192bff,[]),
  (59,0x1244d9bf,[51203,50207]),
  (61,0x2121ebbf,[54907,27397]),
  (67,0x10283bbf,[46201,20101]),
  (71,0x8002bbbf,[51503,45413]),
  (73,0x2017bbf,[9049,7699]),
  (79,0x1013bbf,[40597,35107]),
  (83,0x1ebff,[17489,9701])]
private def g17_31p1 : List Row := [(89,0x223bbf,[25073,12743]),
  (97,0x2000bbbf,[32101,29329]),
  (101,0x8e9bf,[35573]),
  (103,0x473bf,[22081,16369]),
  (107,0x13bf,[24221,21599]),
  (109,0x10073bf,[29173]),
  (113,0xbbbf,[13379]),
  (127,0x401bbf,[19219]),
  (131,0x90bbf,[21677,20807]),
  (137,0xbbf,[21191]),
  (139,0xb8bf,[21097,20467]),
  (149,0x220bf,[24287])]
private def g17_31p2 : List Row := [(151,0x880bf,[23773])]
private def g17_31 : List Row := g17_31p0 ++ g17_31p1 ++ g17_31p2
private def g17_37p0 : List Row := [(41,0x804471afff,[23531,11831]),
  (43,0x82757bf,[52447,48067]),
  (47,0x80066b7bf,[34043,23423]),
  (53,0x2000000377bf,[36083,23873]),
  (59,0x281000f53f,[18671,9179]),
  (61,0x94b7bf,[26839,17959]),
  (67,0x24a773f,[36217,23917]),
  (71,0x4f7bf,[41669]),
  (73,0x477bf,[28597]),
  (79,0x90565bf,[25759,17041]),
  (83,0x1004c7bf,[7193]),
  (89,0x80000417bf,[14771,13511])]
private def g17_37p1 : List Row := [(97,0x773f,[18463,12763]),
  (101,0x405110273f,[16139]),
  (103,0xa0c7bf,[29593]),
  (107,0x4417bf,[23327,22007]),
  (109,0x333bf,[25471,20719]),
  (113,0x400006073f,[17513]),
  (127,0x395be,[22783]),
  (131,0x80023bf,[20591,17921]),
  (137,0x443f,[18833]),
  (139,0x80553e,[22381,20701])]
private def g17_37 : List Row := g17_37p0 ++ g17_37p1
private def g17_41p0 : List Row := [(43,0xa030ddbf,[57731,23951]),
  (47,0x10000000f0fbf,[49741,39289]),
  (53,0x2026fbf,[21529,11299]),
  (59,0xc6cdbf,[43237,14923]),
  (61,0x800014cdbf,[35843,33977]),
  (67,0x308fbf,[37319]),
  (71,0x2012edbf,[21193,14317]),
  (73,0x810561bf,[21059]),
  (79,0x4adbf,[32363]),
  (83,0x242bbf,[17029,10891]),
  (89,0x6dbf,[18763,13933]),
  (97,0x400000045fbf,[19241,15791])]
private def g17_41p1 : List Row := [(101,0x2885ff,[18133,11863]),
  (103,0x4309bf,[18311,12911]),
  (107,0x2c7bf,[15229]),
  (109,0x107bf,[20777,17417]),
  (113,0x2003103bf,[14659]),
  (127,0xbbf,[17669]),
  (131,0x41ff,[20443,18583]),
  (137,0x53f,[20479,20281]),
  (139,0x243f,[19493])]
private def g17_41 : List Row := g17_41p0 ++ g17_41p1
private def g17_43p0 : List Row := [(47,0x104078fbf,[39167]),
  (53,0x8010080a4fbf,[10163,5633]),
  (59,0x149dbf,[37199,27029]),
  (61,0x200000004cfbf,[24259,21631]),
  (67,0x28ceaf,[37477]),
  (71,0x1717bf,[28871]),
  (73,0xdbbf,[23563,17077]),
  (79,0x805bbe,[20866,15844]),
  (83,0xa807bf,[11243]),
  (89,0x88fbf,[7949]),
  (97,0x2099bf,[11083]),
  (101,0x57bf,[12401])]
private def g17_43p1 : List Row := [(103,0x8004ebf,[14533,11827]),
  (107,0x155bf,[23747,14327]),
  (109,0x8545bf,[19879,15559]),
  (113,0xfbf,[23063,18773]),
  (127,0x6bf,[21433,17527]),
  (131,0x5092f,[18071,18041]),
  (137,0x2af,[19883,19547]),
  (139,0x3f,[19639,19471])]
private def g17_43 : List Row := g17_43p0 ++ g17_43p1
private def g17_47p0 : List Row := [(53,0x50f2fbf,[10627,6637]),
  (59,0x40003fbf,[33199,21649]),
  (61,0x85b3bf,[39371,37901]),
  (67,0x10013fbf,[26783]),
  (71,0x80003bebf,[28051,24049]),
  (73,0x1b6bf,[30887,26633]),
  (79,0x83bbf,[21821,10931]),
  (83,0x1497bf,[13537]),
  (89,0x133bf,[26701,12739]),
  (97,0x3027bf,[10037]),
  (101,0x9ebf,[]),
  (103,0x10037bf,[19463,13187])]
private def g17_47p1 : List Row := [(107,0x113bf,[21403,11953]),
  (109,0x516bf,[21401,19139]),
  (113,0x22f3f,[17383,16867]),
  (127,0x484bf,[17753]),
  (131,0xa23f,[18289])]
private def g17_47 : List Row := g17_47p0 ++ g17_47p1
private def g17_53p0 : List Row := [(59,0x8067f3f,[3859]),
  (61,0x45c733f,[30689,17819,9851]),
  (67,0x2006fbf,[14327]),
  (71,0x80000820fbf,[15559,5641]),
  (73,0x50207bf,[18257,6203]),
  (79,0x200502bbf,[24239]),
  (83,0x80dbf,[25813,24217]),
  (89,0x80006bbf,[14359,11659]),
  (97,0x107bf,[20903]),
  (101,0xfbe,[20479,18061]),
  (103,0x2040e9f,[15467,15107]),
  (107,0x24f3e,[12757,12172])]
private def g17_53p1 : List Row := [(109,0x410dbf,[14279]),
  (113,0x27bf,[17317]),
  (127,0x13f,[16847,16397])]
private def g17_53 : List Row := g17_53p0 ++ g17_53p1
private def g17_59p0 : List Row := [(61,0x846b3f,[23393]),
  (67,0x4079bf,[28799,13841]),
  (71,0x1021fbf,[11047]),
  (73,0x40003dbf,[25541,8291]),
  (79,0xefbf,[15023,8513]),
  (83,0x1000008dbf,[24001,21139]),
  (89,0x689bf,[13597]),
  (97,0x4002000153f,[19451]),
  (101,0x88d3f,[18037,10303]),
  (103,0x39bf,[14411]),
  (107,0x3bf,[18211,14659]),
  (109,0x593f,[13763])]
private def g17_59p1 : List Row := [(113,0x400893f,[17581,16339])]
private def g17_59 : List Row := g17_59p0 ++ g17_59p1
private def g17_61 : List Row := [(67,0x821a7bf,[11461]),
  (71,0xeebf,[25253]),
  (73,0x97dbf,[10519,6649]),
  (79,0x1008023bf,[21037]),
  (83,0x4a3bf,[23021,12941]),
  (89,0x163bf,[12563,12473]),
  (97,0x4dbf,[18871]),
  (101,0x3bf,[15497,12743]),
  (103,0x2bbf,[16189,14629]),
  (107,0x808abf,[15731]),
  (109,0xb3af,[17413,13687]),
  (113,0x20073f,[15149,12821])]
private def g17_67 : List Row := [(71,0x80176bf,[19211]),
  (73,0x347bf,[20407,10117]),
  (79,0x1fff,[20599,7411]),
  (83,0x102bbf,[12713]),
  (89,0x5cbf,[10529,10091]),
  (97,0x1008863f,[17053]),
  (101,0x400233f,[14939]),
  (103,0x84cbf,[15247,12973]),
  (107,0x118bf,[15347,13067]),
  (109,0x13af,[15721,14689]),
  (113,0x123e,[13982,13418])]
private def g17_71 : List Row := [(73,0x2a7ff,[15551,14219]),
  (79,0x803d9f,[16733,9917]),
  (83,0x1024bbf,[17299,8719]),
  (89,0x17bf,[]),
  (97,0x10002b3f,[]),
  (101,0x3be,[15793,11083]),
  (103,0x40000304bf,[14249]),
  (107,0xcbf,[14461,12799]),
  (109,0x43af,[14663]),
  (113,0x80103f,[14419,13201])]
private def g17_73 : List Row := [(79,0x4123bf,[17389]),
  (83,0x8027bf,[12827,11807]),
  (89,0x26e3f,[16799]),
  (97,0x8014bf,[14713,10513]),
  (101,0x1d3f,[14279,11819]),
  (103,0x402002bf,[12487,12283]),
  (107,0xbbe,[12413,11663]),
  (109,0x12be,[13666,13231]),
  (113,0x103f,[14207,13427])]
private def g17_79 : List Row := [(83,0x49bf,[14501,12959]),
  (89,0x233bf,[14627]),
  (97,0x13bf,[10249]),
  (101,0x10000000033f,[13997,12587]),
  (103,0x199f,[13351,12289]),
  (107,0x8bf,[12809,12479]),
  (109,0x6af,[13327]),
  (113,0x22f,[13061])]
private def g17_83 : List Row := [(89,0x17bf,[9169]),
  (97,0x5bf,[12557]),
  (101,0xe3f,[12631]),
  (103,0x2ff,[13613,12473]),
  (107,0x1af,[12937,11797]),
  (109,0x1af,[12671,12119])]
private def g17_89 : List Row := [(97,0x405bf,[9749,9491]),
  (101,0x613f,[]),
  (103,0x69f,[12479,11471]),
  (107,0x4be,[11659]),
  (109,0x2f,[12107,11957])]
private def g17_97 : List Row := [(101,0x63f,[]),
  (103,0x2043e,[11212,10783])]
private def g17_101 : List Row := [(103,0x11ae,[10841])]
private def g19_23p0 : List Row := [(29,0x2028a49efc7f,[64433,54683]),
  (31,0x24c36fa7f,[47083]),
  (37,0x20c9f67f,[22741,12841]),
  (41,0x2042e6eff,[37067,35603]),
  (43,0x69ddeff,[92461,13681]),
  (47,0x2000891be7f,[73319,34511]),
  (53,0x40001167e7f,[44939]),
  (59,0x2804fe7f,[73217,63827]),
  (61,0x44a17e7f,[63247,24823]),
  (67,0x83de7f,[33991,6709]),
  (71,0xbe7f,[53777,11597]),
  (73,0x8000bbe7f,[43339,17551])]
private def g19_23p1 : List Row := [(79,0x157e7f,[46807,16183]),
  (83,0x316e7f,[22541]),
  (89,0x435e7f,[41603,29423]),
  (97,0x4d67f,[40219,13861]),
  (101,0x213e7f,[21977,20897]),
  (103,0x84002011767f,[19429]),
  (107,0x9be7f,[31631,18059]),
  (109,0xa767f,[37813,22777]),
  (113,0x882ae7f,[34439,14591]),
  (127,0x977f,[32401,29581]),
  (131,0x2007c7f,[27227]),
  (137,0x8040aa7f,[26519])]
private def g19_23p2 : List Row := [(139,0x367f,[31627,24763,22327]),
  (149,0x167f,[25373,24023]),
  (151,0x527f,[30007]),
  (157,0x467f,[29089]),
  (163,0xc7f,[27751])]
private def g19_23 : List Row := g19_23p0 ++ g19_23p1 ++ g19_23p2
private def g19_29p0 : List Row := [(31,0x180071f9ff,[95299,5209]),
  (37,0x4ed757f,[80233,27733]),
  (41,0x1920ed7f,[56939,42431,26051]),
  (43,0x802001b9d7f,[83887,48313]),
  (47,0x27fd7f,[24977,9437]),
  (53,0x6a8757f,[63797,51257]),
  (59,0x28cfd7f,[16979,4421]),
  (61,0xcfd7f,[46909]),
  (67,0x20042015dff,[44173,19087]),
  (71,0x40bd7f,[35741,35129]),
  (73,0x1028757f,[42337]),
  (79,0x5065d7f,[29881])]
private def g19_29p1 : List Row := [(83,0x800002a97f,[39407]),
  (89,0xcd57f,[33329,26399]),
  (97,0x757f,[28597]),
  (101,0x52157f,[]),
  (103,0x2e7d7f,[26077,16447]),
  (107,0x23d7f,[16127,15137]),
  (109,0x101517f,[24181,19309]),
  (113,0x21d47f,[21227]),
  (127,0x100002347f,[21367]),
  (131,0x44d7f,[27449,24341]),
  (137,0x204c7f,[25583,25373]),
  (139,0x2417f,[24721])]
private def g19_29p2 : List Row := [(149,0x117f,[24359,22949]),
  (151,0x17e,[])]
private def g19_29 : List Row := g19_29p0 ++ g19_29p1 ++ g19_29p2
private def g19_31p0 : List Row := [(37,0x10059f37f,[59987]),
  (41,0x200082deb7f,[75589,42061]),
  (43,0x400020fdb7f,[62273,44633]),
  (47,0x20000101a3b7f,[54697,29287]),
  (53,0x20302b7f,[62287]),
  (59,0x80f97f,[4591]),
  (61,0x20019b7f,[38321]),
  (67,0x311797f,[22157,9557]),
  (71,0x55937f,[31861]),
  (73,0x240f97f,[12473,6047]),
  (79,0x2005b7f,[25841,8051]),
  (83,0x104008237f,[25933])]
private def g19_31p1 : List Row := [(89,0x207397f,[21829,8431]),
  (97,0x34197f,[22553]),
  (101,0x5b7f,[30931,20929]),
  (103,0x10019fb7f,[13523,11807]),
  (107,0x2b7f,[27673,24103]),
  (109,0x22237f,[25901]),
  (113,0x24337f,[28183,20497]),
  (127,0x24837f,[24977]),
  (131,0x24037f,[25429]),
  (137,0x8100137f,[23797]),
  (139,0x20117f,[22571]),
  (149,0x400006f,[22261])]
private def g19_31 : List Row := g19_31p0 ++ g19_31p1
private def g19_37p0 : List Row := [(41,0x5ae77f,[62497,57283]),
  (43,0x200000001d77f,[56801,48179]),
  (47,0x801003977f,[60019,2671]),
  (53,0x41777f,[22861,14941]),
  (59,0x4f77f,[35953,7753]),
  (61,0x28637f,[27407]),
  (67,0x2008840377f,[37481,9329]),
  (71,0x100000040277f,[22027,21517,10057]),
  (73,0x100008002357f,[30389]),
  (79,0x8977f,[26633,22307]),
  (83,0x7267f,[24529,18211]),
  (89,0x4000937f,[21487,12343])]
private def g19_37p1 : List Row := [(97,0x4410277f,[14711]),
  (101,0x26237f,[19447]),
  (103,0x150a73f,[10781]),
  (107,0x80000267f,[19081]),
  (109,0xc0000037f,[14957]),
  (113,0x277f,[17911,15739]),
  (127,0x4000000137f,[22109]),
  (131,0x57f,[20203]),
  (137,0x8035f,[19519,19141]),
  (139,0x205f,[20423])]
private def g19_37 : List Row := g19_37p0 ++ g19_37p1
private def g19_41p0 : List Row := [(43,0x811cf7f,[37657,29527,20617]),
  (47,0x2004045877f,[21677]),
  (53,0x8304f7f,[46307,13043]),
  (59,0x84006d7f,[41879,27191]),
  (61,0x8206f7f,[19759,13831]),
  (67,0x200020cb7f,[24637]),
  (71,0x44f7f,[32909]),
  (73,0x402c77f,[33493,19963]),
  (79,0x200004677f,[27241]),
  (83,0x84437f,[29837]),
  (89,0x42f7f,[15641,8951]),
  (97,0x10f7f,[25693,24043])]
private def g19_41p1 : List Row := [(101,0x2f7f,[23189,15599]),
  (103,0x80807ff,[18163,15727]),
  (107,0x1477f,[12653,12203]),
  (109,0x477f,[18439,17581]),
  (113,0x1002057f,[22073]),
  (127,0x10087f,[18313]),
  (131,0x71f,[18371,17891])]
private def g19_41 : List Row := g19_41p0 ++ g19_41p1
private def g19_43p0 : List Row := [(47,0x5219f7f,[36079,8059]),
  (53,0x10155b7f,[37771,10771]),
  (59,0x400029f7f,[40147,31357]),
  (61,0x821c77f,[26723,19937]),
  (67,0x10025f7f,[32171,23789]),
  (71,0x403977f,[26113,12613]),
  (73,0xd77f,[26261]),
  (79,0x200c77f,[18143]),
  (83,0xc77f,[20101,16459]),
  (89,0x40109f3f,[24943,8527]),
  (97,0x80f7f,[23711,23339]),
  (101,0x44f7f,[15667,11617])]
private def g19_43p1 : List Row := [(103,0xcb7f,[17921,13631]),
  (107,0x8000000457f,[15139,11731]),
  (109,0x1457f,[17183]),
  (113,0x20010827f,[13669]),
  (127,0x42033f,[18401]),
  (131,0x8000100014f,[17383])]
private def g19_43 : List Row := g19_43p0 ++ g19_43p1
private def g19_47p0 : List Row := [(53,0x3c3f3f,[10781]),
  (59,0x8c377f,[35027]),
  (61,0xa1a77f,[16693,11437]),
  (67,0x100a003f7f,[12709]),
  (71,0x203e7f,[25397,14177]),
  (73,0x29e7f,[25849,10051]),
  (79,0xbe7f,[20413,19993]),
  (83,0x6a73f,[12179,10589]),
  (89,0x31373f,[11213]),
  (97,0x200210327f,[15559]),
  (101,0x20267f,[14717,13823]),
  (103,0x20000008973f,[14551])]
private def g19_47p1 : List Row := [(107,0x1077f,[19769,17291]),
  (109,0xa3ff,[16543,16447]),
  (113,0x10057f,[14639]),
  (127,0x61f,[16759])]
private def g19_47 : List Row := g19_47p0 ++ g19_47p1
private def g19_53p0 : List Row := [(59,0x10000c7f3f,[26867,18797]),
  (61,0x804044b7f,[12877,3823]),
  (67,0x804425f7f,[24589,6319]),
  (71,0x35f7f,[11273,5963]),
  (73,0xc517f,[9181]),
  (79,0x200008375f,[14803]),
  (83,0x200008273f,[11519]),
  (89,0x8002373f,[20903,18467]),
  (97,0x404f5f,[17341]),
  (101,0x104173f,[14813]),
  (103,0x240177f,[17011]),
  (107,0x4037f,[15179])]
private def g19_53p1 : List Row := [(109,0x57f,[18157,13207]),
  (113,0x200147e,[17009,14789])]
private def g19_53 : List Row := g19_53p0 ++ g19_53p1
private def g19_59p0 : List Row := [(61,0x486b7f,[18079,8329]),
  (67,0x1903f7f,[16417,10333]),
  (71,0x7d7f,[14939,14051]),
  (73,0x41004d7f,[8923]),
  (79,0x357f,[6379]),
  (83,0x40006d3f,[9833,6947]),
  (89,0x80000001f7f,[19001]),
  (97,0x457f,[13513]),
  (101,0x480057f,[15539]),
  (103,0xbd3f,[14887]),
  (107,0x477e,[14057]),
  (109,0x77f,[12469])]
private def g19_59p1 : List Row := [(113,0x2047e,[15383])]
private def g19_59 : List Row := g19_59p0 ++ g19_59p1
private def g19_61 : List Row := [(67,0x100085f7f,[23297,21557]),
  (71,0x20008f7f,[17551,10501]),
  (73,0x1001005b7f,[10547]),
  (79,0x8002b7f,[14711]),
  (83,0x2d7f,[15427,8713]),
  (89,0x40009297f,[8839]),
  (97,0xe7f,[17177,15263]),
  (101,0x18b3f,[16369,12829]),
  (103,0x4e7f,[16607,13037]),
  (107,0x433f,[13423,11533]),
  (109,0x563f,[13049]),
  (113,0x20047f,[13903])]
private def g19_67 : List Row := [(71,0x4000577f,[18583]),
  (73,0x567f,[20171]),
  (79,0x24f7f,[11717,9467]),
  (83,0x8f7e,[18169,8989]),
  (89,0x401273f,[8677]),
  (97,0x20000d3f,[14051,12959]),
  (101,0x73f,[14977,11743]),
  (103,0x5b3f,[10949]),
  (107,0x2143f,[12451]),
  (109,0x507f,[13613,12227]),
  (113,0x53f,[12841])]
private def g19_71 : List Row := [(73,0x937f,[18757]),
  (79,0x400000b7f,[17401]),
  (83,0x1057f,[10133,9137]),
  (89,0x1000e7f,[9419]),
  (97,0x4d5f,[10333]),
  (101,0x37f,[13679]),
  (103,0x8004a41f,[13897]),
  (107,0x27f,[12977,12143]),
  (109,0x23f,[12799,12781]),
  (113,0x15e,[12893])]
private def g19_73 : List Row := [(79,0x40f7f,[16223,7253]),
  (83,0x80002067f,[15559]),
  (89,0x257f,[12487,12157]),
  (97,0x2057f,[12449,11549]),
  (101,0x80413f,[]),
  (103,0x77e,[13571,11171]),
  (107,0x47f,[12541]),
  (109,0xff,[12917,12413])]
private def g19_79 : List Row := [(83,0xa57e,[15877,9403]),
  (89,0x40f5f,[14431]),
  (97,0x2055f,[12713]),
  (101,0x57f,[13099]),
  (103,0x461f,[11783,10907]),
  (107,0x15f,[12043]),
  (109,0x12f,[12011])]
private def g19_83 : List Row := [(89,0x8857f,[12407,8777]),
  (97,0x207f,[11161]),
  (101,0x57f,[11597,10937]),
  (103,0x823f,[11959,11821]),
  (107,0x5f,[11729])]
private def g19_89 : List Row := [(97,0x215f,[11773,9817]),
  (101,0x233e,[11651]),
  (103,0x45f,[10783,10657])]
private def g19_97 : List Row := [(101,0x403f,[10573])]
private def g23_29p0 : List Row := [(31,0x100208d78ff,[87167,46457]),
  (37,0x438f4ff,[66971,34829]),
  (41,0x4080176cff,[23707,13327]),
  (43,0x10042459cff,[63179,33791]),
  (47,0x101f9cff,[34159,8119]),
  (53,0x200574ff,[36919,9871]),
  (59,0x214bcff,[27163,3853]),
  (61,0xa00fcff,[47207,12113]),
  (67,0x403fcff,[29681,14081]),
  (71,0x800000634cff,[37447,20857]),
  (73,0x80000205eff,[32381,8861]),
  (79,0x7cff,[35837])]
private def g23_29p1 : List Row := [(83,0x8002f4ff,[22921,21859]),
  (89,0x10d8ff,[27943,23467]),
  (97,0x1078ff,[26981]),
  (101,0x13a8ff,[21733,21493]),
  (103,0x21098ff,[23981]),
  (107,0x4004cff,[15859]),
  (109,0x20d8ff,[24767]),
  (113,0x9cff,[16129,12919]),
  (127,0x8000000cff,[17159]),
  (131,0x947f,[22153,21997]),
  (137,0x47f,[21289,19441]),
  (139,0x107f,[19367])]
private def g23_29 : List Row := g23_29p0 ++ g23_29p1
private def g23_31p0 : List Row := [(37,0x601bb3ff,[52051,25021]),
  (41,0x942b4aff,[5303]),
  (43,0x81fd2ff,[31351,15361]),
  (47,0x20033aff,[37781]),
  (53,0x4951aff,[21929]),
  (59,0x2080eaff,[40427,21347]),
  (61,0x20daff,[32173,31063]),
  (67,0x802faef,[41149,33739,24379]),
  (71,0x100000daff,[7523]),
  (73,0x22202b8ff,[32761,32041]),
  (79,0x32abf,[25147,13333]),
  (83,0x4008aaff,[28961])]
private def g23_31p1 : List Row := [(89,0x1038ff,[29927,25463]),
  (97,0x1000003aff,[17761]),
  (101,0x8138bf,[19853,14513]),
  (103,0x622ff,[22261,19051]),
  (107,0x10aff,[24029,23411]),
  (109,0xb2ff,[]),
  (113,0x46abf,[18311]),
  (127,0x18fe,[21559,20989]),
  (131,0x142ff,[17543]),
  (137,0xef,[20411,20201]),
  (139,0x8be,[19693])]
private def g23_31 : List Row := g23_31p0 ++ g23_31p1
private def g23_37p0 : List Row := [(41,0x82a6ff,[7019,3149]),
  (43,0x100c5d6ff,[26713]),
  (47,0x405b6ff,[43853,15473]),
  (53,0x8176ff,[29213,28907,23993]),
  (59,0x20b67f,[]),
  (61,0x4136ff,[21829,8431]),
  (67,0x81b3ff,[25477,7933]),
  (71,0x810116ff,[7289,6101]),
  (73,0x437ff,[26563,10267]),
  (79,0x200136bf,[24511]),
  (83,0x266ff,[13667,10877]),
  (89,0x40914ff,[14759])]
private def g23_37p1 : List Row := [(97,0x20000016ff,[14143]),
  (101,0x2006ff,[19001,17219]),
  (103,0x417ff,[22153,21313]),
  (107,0x34ff,[19583,15563]),
  (109,0x6326f,[19699,14431]),
  (113,0x26bf,[19637,16517]),
  (127,0x67f,[17623,16633]),
  (131,0x43f,[17471,17219])]
private def g23_37 : List Row := g23_37p0 ++ g23_37p1
private def g23_41p0 : List Row := [(43,0x800248cff,[45359,4451]),
  (47,0x400040eff,[35281,16459]),
  (53,0x190eff,[29881,20989]),
  (59,0xe6ff,[35863,34687]),
  (61,0x808eff,[8513]),
  (67,0xa8eff,[17099,7439]),
  (71,0x20c6ff,[22357,8077]),
  (73,0x286ff,[21401,7739]),
  (79,0x30eff,[18917,9743]),
  (83,0x1000000504ff,[24859,11701]),
  (89,0x8eef,[21583,9493]),
  (97,0x6ff,[21701,9461])]
private def g23_41p1 : List Row := [(101,0x4002ff,[14893,10207]),
  (103,0xa06df,[20021,11621]),
  (107,0x6ff,[13669,12799]),
  (109,0x42ff,[16103,13823]),
  (113,0x1022ff,[15049]),
  (127,0x6f,[16229])]
private def g23_41 : List Row := g23_41p0 ++ g23_41p1
private def g23_43p0 : List Row := [(47,0x206196ff,[13397,7727]),
  (53,0x10111eef,[37517,20297,13157]),
  (59,0x48eff,[9791,3569]),
  (61,0x200000000deff,[8629]),
  (67,0x20a8eef,[14653,6883]),
  (71,0x10fff,[24929,19391]),
  (73,0x686ff,[23497,15307]),
  (79,0x400000056ff,[21589,8941]),
  (83,0x1dcef,[17093,14747]),
  (89,0x211cef,[16421,9131]),
  (97,0x8967f,[14983]),
  (101,0x81eff,[14621,11051])]
private def g23_43p1 : List Row := [(103,0x444bf,[15643,13753]),
  (107,0xcff,[18047]),
  (109,0x10000502ef,[13981]),
  (113,0x1e7f,[16223,13913])]
private def g23_43 : List Row := g23_43p0 ++ g23_43p1
private def g23_47p0 : List Row := [(53,0x61eff,[19333]),
  (59,0x23aff,[]),
  (61,0x113aff,[16361]),
  (67,0x11b67f,[7433]),
  (71,0x2eff,[21661,9649]),
  (73,0x36ff,[17957,12653]),
  (79,0x2e7f,[18731,8699]),
  (83,0x30eff,[14947,12973]),
  (89,0x40019ff,[15661,12601]),
  (97,0x100002ff,[18047]),
  (101,0x1adf,[17851,14281]),
  (103,0x22ff,[12317])]
private def g23_47p1 : List Row := [(107,0x40cff,[12043]),
  (109,0xd02ef,[16631]),
  (113,0x87f,[15307,12823])]
private def g23_47 : List Row := g23_47p0 ++ g23_47p1
private def g23_53p0 : List Row := [(59,0x20434ff,[24499]),
  (61,0x200000138ff,[15161]),
  (67,0x11eff,[22703,16703]),
  (71,0x4000001aff,[21991]),
  (73,0x1cff,[13187]),
  (79,0x10001edf,[16619,16361]),
  (83,0x6cff,[15553,12907]),
  (89,0x58ff,[12799]),
  (97,0x1046ff,[13163]),
  (101,0xc04ef,[13159,10321]),
  (103,0x4000429f,[13397,10667]),
  (107,0x20ff,[])]
private def g23_53p1 : List Row := [(109,0x187f,[12959,12161]),
  (113,0x63f,[13087])]
private def g23_53 : List Row := g23_53p0 ++ g23_53p1
private def g23_59p0 : List Row := [(61,0x3028ff,[10343]),
  (67,0x23dff,[15809,5381]),
  (71,0x809cff,[14797,12403]),
  (73,0x34ff,[19919,12791]),
  (79,0x20844ff,[18077,11357]),
  (83,0x1229ff,[10201,7921]),
  (89,0x20030ff,[11593]),
  (97,0x88ff,[12821,11699]),
  (101,0x8008fe,[13567]),
  (103,0x204ff,[10691]),
  (107,0xff,[13369,13291]),
  (109,0x80ff,[12143])]
private def g23_59p1 : List Row := [(113,0x42e,[12829,12799])]
private def g23_59 : List Row := g23_59p0 ++ g23_59p1
private def g23_61 : List Row := [(67,0x10083aef,[17041,7759]),
  (71,0x100802aff,[8627]),
  (73,0x200026ff,[5881]),
  (79,0x2e7f,[11287,8713]),
  (83,0xeff,[15269,12539]),
  (89,0x84aef,[13577]),
  (97,0x18ff,[14191,12979]),
  (101,0xafe,[11327,10427]),
  (103,0x20ff,[13399,10789]),
  (107,0x23f,[]),
  (109,0x20000000226e,[12487])]
private def g23_67 : List Row := [(71,0x802cff,[9689,8051]),
  (73,0x2a0ff,[6733,5743]),
  (79,0x56ff,[11719,10921]),
  (83,0x122ff,[14327,9257]),
  (89,0x4008ff,[13859,10709]),
  (97,0x2a7f,[12757,11413]),
  (101,0x6af,[12641,12101]),
  (103,0x20bf,[12277,11413]),
  (107,0xef,[11897]),
  (109,0xe,[])]
private def g23_71 : List Row := [(73,0x252fe,[14381,12431]),
  (79,0x28cbf,[8717]),
  (83,0x20006bf,[9421,7549]),
  (89,0x2eef,[12757,10807]),
  (97,0x20c6f,[10079]),
  (101,0x104bf,[10603]),
  (103,0x103f,[11681,11129])]
private def g23_73 : List Row := [(79,0x28ff,[14731,9631]),
  (83,0x20044ff,[12713]),
  (89,0x2004ef,[12671,10019]),
  (97,0xff,[10663,9487]),
  (101,0xff,[11351]),
  (103,0x47f,[11533])]
private def g23_79 : List Row := [(83,0x10aff,[10979]),
  (89,0x6ff,[10433,9047]),
  (97,0x402cf,[10939,10729]),
  (101,0x2af,[10793]),
  (103,0x17,[10651])]
private def g23_83 : List Row := [(89,0x227f,[10201,9949]),
  (97,0xff,[9923]),
  (101,0x20f,[10291,10249])]
private def g23_89 : List Row := [(97,0x26e,[9629])]
private def g29_31p0 : List Row := [(37,0x80000be1ff,[57643]),
  (41,0x1000002a9ff,[22019,13829]),
  (43,0x2002009d1ff,[32017,10177]),
  (47,0x17b9ff,[45257,32327]),
  (53,0x2429ff,[32297,18023]),
  (59,0x200081dff,[19919,6029]),
  (61,0xf1ff,[26791]),
  (67,0x8219ff,[17923]),
  (71,0x8451ff,[22949]),
  (73,0x100031ff,[25957,8467]),
  (79,0x800039ff,[25849,14731]),
  (83,0x100209ff,[25307])]
private def g29_31p1 : List Row := [(89,0x2080019ff,[9221,8369]),
  (97,0x697f,[17593]),
  (101,0x39ff,[16139,11351]),
  (103,0x69ff,[21253,13843]),
  (107,0x441ff,[20753]),
  (109,0x811ff,[19291,13081]),
  (113,0x317f,[19463,18143]),
  (127,0xfe,[17503,16672])]
private def g29_31 : List Row := g29_31p0 ++ g29_31p1
private def g29_37p0 : List Row := [(41,0x9c5ff,[34817,15287]),
  (43,0x10003705ff,[27211,15439]),
  (47,0x802b5ff,[39581,17099]),
  (53,0x40875ff,[26951]),
  (59,0x40000015ff,[5633]),
  (61,0x835ff,[12547,7717]),
  (67,0x4100657f,[20101,13231]),
  (71,0x800251ff,[21113]),
  (73,0x80477f,[13081,13009,11959]),
  (79,0xc5ff,[14197]),
  (83,0x10205ff,[14759,13571]),
  (89,0x800045ff,[20747,16553])]
private def g29_37p1 : List Row := [(97,0x51ff,[16831,11779]),
  (101,0x51ff,[16463,12647]),
  (103,0x8021ff,[16729,13831]),
  (107,0x50ff,[13241,13031]),
  (109,0x800000017f,[]),
  (113,0x1107f,[15299,12989])]
private def g29_37 : List Row := g29_37p0 ++ g29_37p1
private def g29_41p0 : List Row := [(43,0x2200cdff,[3023,2777]),
  (47,0x21a9ff,[28837,26287]),
  (53,0x22dff,[10093]),
  (59,0x8c89bf,[22369,8269]),
  (61,0x1000089ff,[20399,20351]),
  (67,0x11245bf,[10163]),
  (71,0x800102ff7,[21061,18409]),
  (73,0xc49ff,[8033]),
  (79,0x400129ff,[17909,17219]),
  (83,0xa49ff,[8563,7627]),
  (89,0x1801ff,[11701]),
  (97,0x61ff,[17333,15287])]
private def g29_41p1 : List Row := [(101,0x41e13f,[12721]),
  (103,0x45bf,[15017]),
  (107,0x2009fe,[12703,12043]),
  (109,0x604fe,[12494]),
  (113,0x80ff,[13177])]
private def g29_41 : List Row := g29_41p0 ++ g29_41p1
private def g29_43p0 : List Row := [(47,0x2405409ff,[3671]),
  (53,0x14dff,[17189,15989]),
  (59,0x10000000cdff,[20093]),
  (61,0x100000048c57f,[24457]),
  (67,0x404dff,[15619,7261]),
  (71,0x41dff,[15023]),
  (73,0x11ff,[7129,5701]),
  (79,0x5ff,[19867,6763]),
  (83,0x85ff,[13931,9791]),
  (89,0x2497f,[17597]),
  (97,0xd5b7,[11329]),
  (101,0x2048ff,[12347])]
private def g29_43p1 : List Row := [(103,0x847f,[15259,13459]),
  (107,0x11ff,[11621,11489]),
  (109,0x441fe,[14347,13903]),
  (113,0x87f,[12821])]
private def g29_43 : List Row := g29_43p0 ++ g29_43p1
private def g29_47p0 : List Row := [(53,0x50482cff,[26431,3001]),
  (59,0x3dff,[23923,20827]),
  (61,0x4010a87f,[17753,6287]),
  (67,0x803cff,[4871]),
  (71,0x21c7f,[16483,14083]),
  (73,0x10000230ff,[14351,12671]),
  (79,0x1600ff,[14087,9323]),
  (83,0x224ff,[11131,9811]),
  (89,0x1000987f,[14947,13693]),
  (97,0x8997e,[13469,10781]),
  (101,0x10ff,[11173]),
  (103,0x8217f,[11279])]
private def g29_47p1 : List Row := [(107,0x8ef,[13291]),
  (109,0xff,[12143]),
  (113,0x76,[12829])]
private def g29_47 : List Row := g29_47p0 ++ g29_47p1
private def g29_53p0 : List Row := [(59,0x835ff,[10723]),
  (61,0x8000009ff,[4787]),
  (67,0x3064ff,[18701,9431]),
  (71,0x259ff,[12637]),
  (73,0x61ff,[6641,6221]),
  (79,0x29ff,[14387,12107]),
  (83,0x9ff,[11161,9301]),
  (89,0x405fe,[14503,9397]),
  (97,0x400017f,[10121]),
  (101,0x9de,[12757]),
  (103,0x8211f,[11969,11861]),
  (107,0x15e,[11761,11656])]
private def g29_53p1 : List Row := [(109,0xf,[11897])]
private def g29_53 : List Row := g29_53p0 ++ g29_53p1
private def g29_59 : List Row := [(61,0x20069ff,[12371]),
  (67,0x69ff,[13667,11423]),
  (71,0x429ff,[15679,11311]),
  (73,0x65fe,[14933,7487]),
  (79,0x205ff,[11591]),
  (83,0x10017f,[10357,9283]),
  (89,0x17f,[8941,8479]),
  (97,0x20fe,[10817,10448]),
  (101,0x13f,[11299,11029]),
  (103,0x10000000bf,[10613])]
private def g29_61 : List Row := [(67,0x2081ff,[15307]),
  (71,0x4441ff,[]),
  (73,0x60820ff,[15247,8383]),
  (79,0x10000297f,[13159]),
  (83,0x4097f,[7373]),
  (89,0x4009bf,[11351]),
  (97,0x817f,[10207]),
  (101,0x19f,[10739,10679]),
  (103,0x9f,[10753])]
private def g29_67 : List Row := [(71,0x58ff,[13913]),
  (73,0x200024ff,[12619,11821]),
  (79,0x11ff,[12583,10207]),
  (83,0x85bf,[10331]),
  (89,0x10047f,[11423]),
  (97,0x1be,[10261,10156])]
private def g29_71 : List Row := [(73,0x80025bf,[]),
  (79,0x5ff,[7421]),
  (83,0x2d7e,[11413,9598]),
  (89,0x400001fe,[10594]),
  (97,0x176,[9773,9728])]
private def g29_73 : List Row := [(79,0x210fe,[11422,11212]),
  (83,0x860bf,[]),
  (89,0x155f,[9797,8843]),
  (97,0x1f,[9451])]
private def g29_79 : List Row := [(83,0x9df,[10517,9617]),
  (89,0x207f,[9719,8741])]
private def g29_83 : List Row := [(89,0x7f,[9283,8467])]
private def g31_37p0 : List Row := [(41,0x40000401677f,[6043,5527]),
  (43,0x880200853ff,[7349]),
  (47,0x20623ff,[23041,8731]),
  (53,0x2000023ff,[31489,21661]),
  (59,0x80000280b1ff,[24763,20743]),
  (61,0x8133ff,[17417,7583]),
  (67,0xa3ff,[24419,18059]),
  (71,0x88011ff,[20467,5557]),
  (73,0x2000411ff,[12989]),
  (79,0x251ff,[15833]),
  (83,0x400341ff,[12721,9241]),
  (89,0x301ff,[12553,10537])]
private def g31_37p1 : List Row := [(97,0x40000237f,[14981,13031]),
  (101,0x804002ff,[15493]),
  (103,0x201ff,[13829,10721]),
  (107,0x20001ff,[13711]),
  (109,0x1fe,[15767,12032]),
  (113,0x21fe,[15391,14299])]
private def g31_37 : List Row := g31_37p0 ++ g31_37p1
private def g31_41p0 : List Row := [(43,0x40743ff,[30403,8527]),
  (47,0xc52aff,[32807,6557]),
  (53,0x902bff,[27707,24203]),
  (59,0x2bff,[6389,5039]),
  (61,0x400bff,[21181,8389]),
  (67,0x24bbf,[7417]),
  (71,0x423ff,[9431,8339]),
  (73,0x63ff,[19333]),
  (79,0x103ff,[15661]),
  (83,0x1801ff,[8153]),
  (89,0x40287f,[11861,10979]),
  (97,0x23fe,[15112])]
private def g31_41p1 : List Row := [(101,0x29ff,[11021]),
  (103,0x2ff,[15097]),
  (107,0x9bf,[]),
  (109,0x13f,[13591,12979]),
  (113,0xfe,[13157])]
private def g31_41 : List Row := g31_41p0 ++ g31_41p1
private def g31_43p0 : List Row := [(47,0x10818bff,[5251]),
  (53,0x235bff,[8419,6649]),
  (59,0x20002449ff,[11467]),
  (61,0x489ff,[21533,21023]),
  (67,0x154c3ef,[22091,16481]),
  (71,0x11bff,[16483,7747]),
  (73,0x2411ff,[19289,8681]),
  (79,0x1040bff,[8273]),
  (83,0x40000851ff,[11881]),
  (89,0x641ff,[13987]),
  (97,0x2004096f,[13049]),
  (101,0x41ff,[14527])]
private def g31_43p1 : List Row := [(103,0xc1be,[13721,11279]),
  (107,0x10000ff,[13219]),
  (109,0x80ef,[12353,12143]),
  (113,0x1003e,[12829])]
private def g31_43 : List Row := g31_43p0 ++ g31_43p1
private def g31_47p0 : List Row := [(53,0x3bff,[24119,3761]),
  (59,0x39ff,[17093,14867]),
  (61,0x188ff,[13627,4273]),
  (67,0x88297f,[15199,8989]),
  (71,0x20049aff,[15023,14813]),
  (73,0x492ff,[13249]),
  (79,0x2bdf,[11617,11047]),
  (83,0x19ff,[14741,12851]),
  (89,0x200000000a9fe,[14747,13397]),
  (97,0x8000000003df,[10771]),
  (101,0x10ff,[]),
  (103,0x27f,[11899,11569])]
private def g31_47p1 : List Row := [(107,0x40007f,[11621,11489]),
  (109,0xde,[12268])]
private def g31_47 : List Row := g31_47p0 ++ g31_47p1
private def g31_53 : List Row := [(59,0x871ff,[7193]),
  (61,0x129ff,[11617,8353]),
  (67,0x2000000043ef,[13261,5431]),
  (71,0xbbf,[16337]),
  (73,0x431df,[13759,13561]),
  (79,0x31df,[10993,8053]),
  (83,0x419df,[12191]),
  (89,0x121ef,[12737]),
  (97,0x1df,[9829]),
  (101,0x11be,[]),
  (103,0x19f,[11131,11029])]
private def g31_59 : List Row := [(61,0x89ff,[6691]),
  (67,0x11ff,[14527,11083]),
  (71,0x13ff,[9479,9011]),
  (73,0x4011fe,[8812]),
  (79,0x19bf,[13729,8479]),
  (83,0x4000001ff,[7703]),
  (89,0x11bf,[9371]),
  (97,0x37e,[10177,10093]),
  (101,0x13e,[]),
  (103,0x2,[10615,10612])]
private def g31_61 : List Row := [(67,0x82bff,[10427]),
  (71,0x9fe,[8254]),
  (73,0x3ff,[11777]),
  (79,0x9fe,[11624,8549]),
  (83,0xaff,[8707]),
  (89,0x400ff,[8629]),
  (97,0xdf,[10253]),
  (101,0x97,[10381,10309])]
private def g31_67 : List Row := [(71,0x205aff,[10093,9973]),
  (73,0x40304ff,[6329,5471]),
  (79,0x4003ef,[11483,6347]),
  (83,0x9bf,[11071]),
  (89,0x10fe,[9433,8842]),
  (97,0x4000cf,[9599])]
private def g31_71 : List Row := [(73,0x3ff,[10957]),
  (79,0x1000afe,[11311]),
  (83,0x417f,[10613,7793]),
  (89,0x3af,[9809,9041])]
private def g31_73 : List Row := [(79,0x51de,[8807,8093]),
  (83,0xa0ff,[7321]),
  (89,0xff,[9007])]
private def g31_79 : List Row := [(83,0x8df,[7477,7333]),
  (89,0xef,[8779,8269])]
private def g31_83 : List Row := [(89,0x8ee,[8543])]
private def g37_41p0 : List Row := [(43,0xc07ff,[11821,4969]),
  (47,0x120a877f,[24341]),
  (53,0x247df,[2819]),
  (59,0x8000000e7ff,[6143,4757]),
  (61,0x183ff,[17137,7387]),
  (67,0x67ff,[15511]),
  (71,0x2085ff,[13817,9953]),
  (73,0x8eff,[17179,8929]),
  (79,0x444ff,[12997,10573]),
  (83,0x2042bf,[9209,8201]),
  (89,0x5ff,[12413,10343]),
  (97,0x800427e,[12391])]
private def g37_41p1 : List Row := [(101,0xc0bf,[12713,10973]),
  (103,0x4ff,[12541,10789]),
  (107,0x7f,[12011]),
  (109,0x1f,[12073])]
private def g37_41 : List Row := g37_41p0 ++ g37_41p1
private def g37_43p0 : List Row := [(47,0x8517ff,[16747,3877]),
  (53,0x1477f,[15247]),
  (59,0x4457f,[18199,11779]),
  (61,0x10109137f,[15329]),
  (67,0x8000008083ff,[15383,6197]),
  (71,0x105ff,[13399,9871]),
  (73,0x2057f,[5477]),
  (79,0x8815df,[13631,6899]),
  (83,0x457f,[10867,8623]),
  (89,0x10003ff,[11059,8161]),
  (97,0x117f,[12743,12347]),
  (101,0x27f,[10471])]
private def g37_43p1 : List Row := [(103,0x37e,[11507]),
  (107,0x5e,[11512,11503])]
private def g37_43 : List Row := g37_43p0 ++ g37_43p1
private def g37_47 : List Row := [(53,0x236ff,[13103]),
  (59,0x180030ff,[10691,10259]),
  (61,0x277f,[14821,8089]),
  (67,0x377f,[6277]),
  (71,0x1000036fe,[]),
  (73,0x77f,[13843,5923]),
  (79,0x1317f,[14479]),
  (83,0x125ff,[13007,7547]),
  (89,0x857f,[12839]),
  (97,0x107f,[10567,9787]),
  (101,0x207f,[]),
  (103,0x6f,[10963,10663])]
private def g37_53 : List Row := [(59,0x577f,[14621,13859]),
  (61,0x105ff,[7129]),
  (67,0x402575f,[11887]),
  (71,0x80137f,[12539,8051]),
  (73,0x1447f,[10477]),
  (79,0x479f,[10231]),
  (83,0x2ff,[12197,8363]),
  (89,0x1ff,[10181,9539]),
  (97,0x2003f,[10183])]
private def g37_59 : List Row := [(61,0x404001ff,[7177]),
  (67,0x8045ff,[10009]),
  (71,0x400155f,[12473,10163]),
  (73,0x85ff,[7351]),
  (79,0x31ff,[8167,7507]),
  (83,0x67f,[9419,7379]),
  (89,0x115f,[9983,8873]),
  (97,0xe,[9424])]
private def g37_61 : List Row := [(67,0x227f,[10169,7661]),
  (71,0x837f,[10267,6373]),
  (73,0x1ff,[8219,6269]),
  (79,0x84057e,[10457]),
  (83,0x1ff,[10669]),
  (89,0x100000fe,[])]
private def g37_67 : List Row := [(71,0xa5bf,[8821]),
  (73,0x20037f,[7313]),
  (79,0x25bf,[9221,8969]),
  (83,0x80000000213f,[7327]),
  (89,0x16f,[8209,8179])]
private def g37_71 : List Row := [(73,0x103fe,[9274]),
  (79,0x2000215f,[8317]),
  (83,0x82bf,[7811]),
  (89,0x64f,[8357])]
private def g37_73 : List Row := [(79,0xff,[6509]),
  (83,0x200fe,[7288]),
  (89,0x11f,[8089])]
private def g37_79 : List Row := [(83,0x4be,[7684])]
private def g41_43p0 : List Row := [(47,0x8bff,[12119,6731]),
  (53,0x100dff,[19949,16931,16001]),
  (59,0xbff,[10403]),
  (61,0x8010045ff,[13843,12433]),
  (67,0x849ff,[14629]),
  (71,0x6ff,[11327]),
  (73,0x3ff,[13729,11911]),
  (79,0x1003fe,[12472,10363]),
  (83,0x80009bf,[11411]),
  (89,0x49fe,[12497]),
  (97,0x577,[10501]),
  (101,0x42f,[11057,10613])]
private def g41_43p1 : List Row := [(103,0x21f,[10621])]
private def g41_43 : List Row := g41_43p0 ++ g41_43p1
private def g41_47 : List Row := [(53,0x2aff,[19189,17341]),
  (59,0x17ff,[9133,8287]),
  (61,0x3ff,[14717,6863]),
  (67,0x10cff,[11201,9419]),
  (71,0x504ff,[12643]),
  (73,0x1237f,[13691,13151]),
  (79,0x202ff,[10007,8843]),
  (83,0x80027f,[9511]),
  (89,0xa7f,[9133,8413]),
  (97,0xc7e,[10121]),
  (101,0x1000000e,[])]
private def g41_53 : List Row := [(59,0x7ff,[14323,10663,8737]),
  (61,0x69fe,[15023]),
  (67,0x7df,[9791,4889]),
  (71,0x21ff,[9463]),
  (73,0x121bf,[7289]),
  (79,0x22df,[8027]),
  (83,0x201ff,[8311,8059]),
  (89,0x1bf,[10333]),
  (97,0x96,[9431])]
private def g41_59 : List Row := [(61,0x843bf,[12011,8069]),
  (67,0xa6df,[10847,10613]),
  (71,0x4080008ff,[7351]),
  (73,0x200415f,[6467,5843]),
  (79,0x3df,[9389,7541]),
  (83,0x1ff,[8923,7717]),
  (89,0x51f,[8221,8011])]
private def g41_61 : List Row := [(67,0x8bbf,[10243]),
  (71,0x1ff,[7289]),
  (73,0x81ff,[8713,6733]),
  (79,0x1fe,[8926,7261]),
  (83,0x100001bf,[7913]),
  (89,0x93e,[8564])]
private def g41_67 : List Row := [(71,0xc7f,[9593]),
  (73,0x2ff,[]),
  (79,0xc7f,[7453,6943]),
  (83,0x60be,[8159,7064]),
  (89,0xa0e,[8108])]
private def g41_71 : List Row := [(73,0x1bf,[6833,6563]),
  (79,0x17f,[7829,7229]),
  (83,0x400fe,[7477])]
private def g41_73 : List Row := [(79,0x37e,[8152,7393]),
  (83,0x20be,[7649,6989])]
private def g41_79 : List Row := [(83,0x26e,[7043])]
private def g43_47 : List Row := [(53,0xbff,[4493]),
  (59,0x411098bf,[4229]),
  (61,0x9aff,[7039,3889]),
  (67,0x1eff,[14173]),
  (71,0x204ff,[5669,5591]),
  (73,0x803ff,[10357]),
  (79,0x8ff,[12361,9631]),
  (83,0x2009be,[10007]),
  (89,0x81bf,[9311]),
  (97,0x8de,[10147])]
private def g43_53 : List Row := [(59,0xfff,[5501,4049]),
  (61,0x1aff,[7411]),
  (67,0x477f,[6493,6427]),
  (71,0x5ff,[6791]),
  (73,0x101ff,[7663]),
  (79,0x241ef,[7081]),
  (83,0x7be,[9602]),
  (89,0x40ff,[8501])]
private def g43_59 : List Row := [(61,0x88ff,[11173,5653]),
  (67,0x21bbf,[6709]),
  (71,0x81ff,[8207,6887]),
  (73,0x57f,[]),
  (79,0x4ff,[6247]),
  (83,0x1bf,[8219,6959]),
  (89,0x18f,[8723,8033])]
private def g43_61 : List Row := [(67,0x19ff,[9371,6299]),
  (71,0x102ff,[9973,8053]),
  (73,0x1ff,[7109,6329]),
  (79,0xbef,[7283]),
  (83,0x80bf,[7561]),
  (89,0xcf,[8383,8023])]
private def g43_67 : List Row := [(71,0x2086ef,[9109,8311]),
  (73,0x5bf,[8447]),
  (79,0x19cf,[]),
  (83,0x3af,[7927,7003])]
private def g43_71 : List Row := [(73,0xff,[7069]),
  (79,0x1ef,[7477]),
  (83,0x576,[])]
private def g43_73 : List Row := [(79,0xdf,[7661,6389]),
  (83,0x5f,[7393,7093])]
private def g43_79 : List Row := [(83,0x1080e,[])]
private def g47_53 : List Row := [(59,0x1f7f,[6379]),
  (61,0x109ff,[10151,8339]),
  (67,0x100006ff,[7523]),
  (71,0x20002bf,[10111]),
  (73,0x809df,[10607,10277]),
  (79,0xddf,[9971]),
  (83,0x4071f,[9277,8563]),
  (89,0x2be,[8401,8191])]
private def g47_59 : List Row := [(61,0xb7f,[6887]),
  (67,0x218ff,[7079,4649]),
  (71,0x24ff,[7603]),
  (73,0x40004ff,[7649]),
  (79,0x47f,[8453,8243]),
  (83,0x200093f,[7789]),
  (89,0x2f,[8053,7993])]
private def g47_61 : List Row := [(67,0x38fe,[8941,6889]),
  (71,0x8ff,[]),
  (73,0x1ff,[7279]),
  (79,0x2df,[8257]),
  (83,0x10005f,[8399,6971])]
private def g47_67 : List Row := [(71,0x67f,[6221]),
  (73,0x2000025f,[6337]),
  (79,0x8203f,[6499,6439]),
  (83,0x2000af,[7547])]
private def g47_71 : List Row := [(73,0x420bf,[]),
  (79,0x5be,[7517,6263]),
  (83,0x200f,[7219,7099])]
private def g47_73 : List Row := [(79,0x400007f,[]),
  (83,0x6e,[7013])]
private def g53_59 : List Row := [(61,0x8617f,[9167,8033]),
  (67,0x30711f,[9281,5099]),
  (71,0x5fe,[6277,6082]),
  (73,0xff,[8009,7121]),
  (79,0x21de,[6887,6257]),
  (83,0x12f,[7309])]
private def g53_61 : List Row := [(67,0x3ef,[5449]),
  (71,0x235f,[8123,6557]),
  (73,0x423f,[6619,5419]),
  (79,0x100225f,[7237]),
  (83,0x85e,[7394])]
private def g53_67 : List Row := [(71,0x253f,[6959,6029]),
  (73,0x4bf,[6373,6187]),
  (79,0x128f,[6469])]
private def g53_71 : List Row := [(73,0xff,[5879]),
  (79,0x85e,[])]
private def g53_73 : List Row := [(79,0x9e,[6529,6481])]
private def g59_61 : List Row := [(67,0x37f,[6847,4603]),
  (71,0x4ff,[6491,6449]),
  (73,0x10df,[7453,6313]),
  (79,0x40de,[6871])]
private def g59_67 : List Row := [(71,0x9fe,[5507,5312]),
  (73,0x53e,[5839]),
  (79,0x1f,[6403,6373])]
private def g59_71 : List Row := [(73,0x15f,[6143])]
private def g61_67 : List Row := [(71,0x3fe,[5437]),
  (73,0xfe,[])]
private def g61_71 : List Row := [(73,0xdf,[])]
private def g67_71 : List Row := [(73,0x208f,[5731])]
private def entries : List Group := [
  (3,5,g3_5),
  (3,7,g3_7),
  (3,11,g3_11),
  (3,13,g3_13),
  (3,17,g3_17),
  (3,19,g3_19),
  (3,23,g3_23),
  (3,29,g3_29),
  (3,31,g3_31),
  (3,37,g3_37),
  (3,41,g3_41),
  (3,43,g3_43),
  (3,47,g3_47),
  (3,53,g3_53),
  (3,59,g3_59),
  (3,61,g3_61),
  (3,67,g3_67),
  (3,71,g3_71),
  (3,73,g3_73),
  (3,79,g3_79),
  (3,83,g3_83),
  (3,89,g3_89),
  (3,97,g3_97),
  (3,101,g3_101),
  (3,103,g3_103),
  (3,107,g3_107),
  (3,109,g3_109),
  (3,113,g3_113),
  (3,127,g3_127),
  (3,131,g3_131),
  (3,137,g3_137),
  (3,139,g3_139),
  (3,149,g3_149),
  (3,151,g3_151),
  (5,7,g5_7),
  (5,11,g5_11),
  (5,13,g5_13),
  (5,17,g5_17),
  (5,19,g5_19),
  (5,23,g5_23),
  (5,29,g5_29),
  (5,31,g5_31),
  (5,37,g5_37),
  (5,41,g5_41),
  (5,43,g5_43),
  (5,47,g5_47),
  (5,53,g5_53),
  (5,59,g5_59),
  (5,61,g5_61),
  (5,67,g5_67),
  (5,71,g5_71),
  (5,73,g5_73),
  (5,79,g5_79),
  (5,83,g5_83),
  (5,89,g5_89),
  (5,97,g5_97),
  (5,101,g5_101),
  (5,103,g5_103),
  (5,107,g5_107),
  (5,109,g5_109),
  (5,113,g5_113),
  (5,127,g5_127),
  (5,131,g5_131),
  (5,137,g5_137),
  (7,11,g7_11),
  (7,13,g7_13),
  (7,17,g7_17),
  (7,19,g7_19),
  (7,23,g7_23),
  (7,29,g7_29),
  (7,31,g7_31),
  (7,37,g7_37),
  (7,41,g7_41),
  (7,43,g7_43),
  (7,47,g7_47),
  (7,53,g7_53),
  (7,59,g7_59),
  (7,61,g7_61),
  (7,67,g7_67),
  (7,71,g7_71),
  (7,73,g7_73),
  (7,79,g7_79),
  (7,83,g7_83),
  (7,89,g7_89),
  (7,97,g7_97),
  (7,101,g7_101),
  (7,103,g7_103),
  (7,107,g7_107),
  (7,109,g7_109),
  (7,113,g7_113),
  (7,127,g7_127),
  (11,13,g11_13),
  (11,17,g11_17),
  (11,19,g11_19),
  (11,23,g11_23),
  (11,29,g11_29),
  (11,31,g11_31),
  (11,37,g11_37),
  (11,41,g11_41),
  (11,43,g11_43),
  (11,47,g11_47),
  (11,53,g11_53),
  (11,59,g11_59),
  (11,61,g11_61),
  (11,67,g11_67),
  (11,71,g11_71),
  (11,73,g11_73),
  (11,79,g11_79),
  (11,83,g11_83),
  (11,89,g11_89),
  (11,97,g11_97),
  (11,101,g11_101),
  (11,103,g11_103),
  (11,107,g11_107),
  (11,109,g11_109),
  (13,17,g13_17),
  (13,19,g13_19),
  (13,23,g13_23),
  (13,29,g13_29),
  (13,31,g13_31),
  (13,37,g13_37),
  (13,41,g13_41),
  (13,43,g13_43),
  (13,47,g13_47),
  (13,53,g13_53),
  (13,59,g13_59),
  (13,61,g13_61),
  (13,67,g13_67),
  (13,71,g13_71),
  (13,73,g13_73),
  (13,79,g13_79),
  (13,83,g13_83),
  (13,89,g13_89),
  (13,97,g13_97),
  (13,101,g13_101),
  (13,103,g13_103),
  (13,107,g13_107),
  (17,19,g17_19),
  (17,23,g17_23),
  (17,29,g17_29),
  (17,31,g17_31),
  (17,37,g17_37),
  (17,41,g17_41),
  (17,43,g17_43),
  (17,47,g17_47),
  (17,53,g17_53),
  (17,59,g17_59),
  (17,61,g17_61),
  (17,67,g17_67),
  (17,71,g17_71),
  (17,73,g17_73),
  (17,79,g17_79),
  (17,83,g17_83),
  (17,89,g17_89),
  (17,97,g17_97),
  (17,101,g17_101),
  (19,23,g19_23),
  (19,29,g19_29),
  (19,31,g19_31),
  (19,37,g19_37),
  (19,41,g19_41),
  (19,43,g19_43),
  (19,47,g19_47),
  (19,53,g19_53),
  (19,59,g19_59),
  (19,61,g19_61),
  (19,67,g19_67),
  (19,71,g19_71),
  (19,73,g19_73),
  (19,79,g19_79),
  (19,83,g19_83),
  (19,89,g19_89),
  (19,97,g19_97),
  (23,29,g23_29),
  (23,31,g23_31),
  (23,37,g23_37),
  (23,41,g23_41),
  (23,43,g23_43),
  (23,47,g23_47),
  (23,53,g23_53),
  (23,59,g23_59),
  (23,61,g23_61),
  (23,67,g23_67),
  (23,71,g23_71),
  (23,73,g23_73),
  (23,79,g23_79),
  (23,83,g23_83),
  (23,89,g23_89),
  (29,31,g29_31),
  (29,37,g29_37),
  (29,41,g29_41),
  (29,43,g29_43),
  (29,47,g29_47),
  (29,53,g29_53),
  (29,59,g29_59),
  (29,61,g29_61),
  (29,67,g29_67),
  (29,71,g29_71),
  (29,73,g29_73),
  (29,79,g29_79),
  (29,83,g29_83),
  (31,37,g31_37),
  (31,41,g31_41),
  (31,43,g31_43),
  (31,47,g31_47),
  (31,53,g31_53),
  (31,59,g31_59),
  (31,61,g31_61),
  (31,67,g31_67),
  (31,71,g31_71),
  (31,73,g31_73),
  (31,79,g31_79),
  (31,83,g31_83),
  (37,41,g37_41),
  (37,43,g37_43),
  (37,47,g37_47),
  (37,53,g37_53),
  (37,59,g37_59),
  (37,61,g37_61),
  (37,67,g37_67),
  (37,71,g37_71),
  (37,73,g37_73),
  (37,79,g37_79),
  (41,43,g41_43),
  (41,47,g41_47),
  (41,53,g41_53),
  (41,59,g41_59),
  (41,61,g41_61),
  (41,67,g41_67),
  (41,71,g41_71),
  (41,73,g41_73),
  (41,79,g41_79),
  (43,47,g43_47),
  (43,53,g43_53),
  (43,59,g43_59),
  (43,61,g43_61),
  (43,67,g43_67),
  (43,71,g43_71),
  (43,73,g43_73),
  (43,79,g43_79),
  (47,53,g47_53),
  (47,59,g47_59),
  (47,61,g47_61),
  (47,67,g47_67),
  (47,71,g47_71),
  (47,73,g47_73),
  (53,59,g53_59),
  (53,61,g53_61),
  (53,67,g53_67),
  (53,71,g53_71),
  (53,73,g53_73),
  (59,61,g59_61),
  (59,67,g59_67),
  (59,71,g59_71),
  (61,67,g61_67),
  (61,71,g61_71),
  (67,71,g67_71)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p0Pass : g3_5p0.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p1Pass : g3_5p1.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p2Pass : g3_5p2.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p3Pass : g3_5p3.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p4Pass : g3_5p4.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p5Pass : g3_5p5.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p6Pass : g3_5p6.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p7Pass : g3_5p7.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5OK : groupPass (3,5,g3_5) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_5,List.all_append,g3_5p0Pass,g3_5p1Pass,g3_5p2Pass,g3_5p3Pass,g3_5p4Pass,g3_5p5Pass,g3_5p6Pass,g3_5p7Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p0Pass : g3_7p0.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p1Pass : g3_7p1.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p2Pass : g3_7p2.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p3Pass : g3_7p3.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p4Pass : g3_7p4.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p5Pass : g3_7p5.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p6Pass : g3_7p6.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7OK : groupPass (3,7,g3_7) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_7,List.all_append,g3_7p0Pass,g3_7p1Pass,g3_7p2Pass,g3_7p3Pass,g3_7p4Pass,g3_7p5Pass,g3_7p6Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p0Pass : g3_11p0.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p1Pass : g3_11p1.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p2Pass : g3_11p2.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p3Pass : g3_11p3.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p4Pass : g3_11p4.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p5Pass : g3_11p5.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11OK : groupPass (3,11,g3_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_11,List.all_append,g3_11p0Pass,g3_11p1Pass,g3_11p2Pass,g3_11p3Pass,g3_11p4Pass,g3_11p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p0Pass : g3_13p0.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p1Pass : g3_13p1.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p2Pass : g3_13p2.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p3Pass : g3_13p3.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p4Pass : g3_13p4.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p5Pass : g3_13p5.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13OK : groupPass (3,13,g3_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_13,List.all_append,g3_13p0Pass,g3_13p1Pass,g3_13p2Pass,g3_13p3Pass,g3_13p4Pass,g3_13p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p0Pass : g3_17p0.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p1Pass : g3_17p1.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p2Pass : g3_17p2.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p3Pass : g3_17p3.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p4Pass : g3_17p4.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p5Pass : g3_17p5.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17OK : groupPass (3,17,g3_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_17,List.all_append,g3_17p0Pass,g3_17p1Pass,g3_17p2Pass,g3_17p3Pass,g3_17p4Pass,g3_17p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p0Pass : g3_19p0.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p1Pass : g3_19p1.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p2Pass : g3_19p2.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p3Pass : g3_19p3.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p4Pass : g3_19p4.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19OK : groupPass (3,19,g3_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_19,List.all_append,g3_19p0Pass,g3_19p1Pass,g3_19p2Pass,g3_19p3Pass,g3_19p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p0Pass : g3_23p0.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p1Pass : g3_23p1.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p2Pass : g3_23p2.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p3Pass : g3_23p3.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p4Pass : g3_23p4.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23OK : groupPass (3,23,g3_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_23,List.all_append,g3_23p0Pass,g3_23p1Pass,g3_23p2Pass,g3_23p3Pass,g3_23p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p0Pass : g3_29p0.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p1Pass : g3_29p1.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p2Pass : g3_29p2.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p3Pass : g3_29p3.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p4Pass : g3_29p4.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29OK : groupPass (3,29,g3_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_29,List.all_append,g3_29p0Pass,g3_29p1Pass,g3_29p2Pass,g3_29p3Pass,g3_29p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p0Pass : g3_31p0.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p1Pass : g3_31p1.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p2Pass : g3_31p2.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p3Pass : g3_31p3.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31OK : groupPass (3,31,g3_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_31,List.all_append,g3_31p0Pass,g3_31p1Pass,g3_31p2Pass,g3_31p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p0Pass : g3_37p0.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p1Pass : g3_37p1.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p2Pass : g3_37p2.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p3Pass : g3_37p3.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37OK : groupPass (3,37,g3_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_37,List.all_append,g3_37p0Pass,g3_37p1Pass,g3_37p2Pass,g3_37p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p0Pass : g3_41p0.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p1Pass : g3_41p1.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p2Pass : g3_41p2.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p3Pass : g3_41p3.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41OK : groupPass (3,41,g3_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_41,List.all_append,g3_41p0Pass,g3_41p1Pass,g3_41p2Pass,g3_41p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p0Pass : g3_43p0.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p1Pass : g3_43p1.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p2Pass : g3_43p2.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p3Pass : g3_43p3.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43OK : groupPass (3,43,g3_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_43,List.all_append,g3_43p0Pass,g3_43p1Pass,g3_43p2Pass,g3_43p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p0Pass : g3_47p0.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p1Pass : g3_47p1.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p2Pass : g3_47p2.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p3Pass : g3_47p3.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47OK : groupPass (3,47,g3_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_47,List.all_append,g3_47p0Pass,g3_47p1Pass,g3_47p2Pass,g3_47p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p0Pass : g3_53p0.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p1Pass : g3_53p1.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p2Pass : g3_53p2.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53OK : groupPass (3,53,g3_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_53,List.all_append,g3_53p0Pass,g3_53p1Pass,g3_53p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p0Pass : g3_59p0.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p1Pass : g3_59p1.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p2Pass : g3_59p2.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59OK : groupPass (3,59,g3_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_59,List.all_append,g3_59p0Pass,g3_59p1Pass,g3_59p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p0Pass : g3_61p0.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p1Pass : g3_61p1.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p2Pass : g3_61p2.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61OK : groupPass (3,61,g3_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_61,List.all_append,g3_61p0Pass,g3_61p1Pass,g3_61p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p0Pass : g3_67p0.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p1Pass : g3_67p1.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p2Pass : g3_67p2.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67OK : groupPass (3,67,g3_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_67,List.all_append,g3_67p0Pass,g3_67p1Pass,g3_67p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p0Pass : g3_71p0.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p1Pass : g3_71p1.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p2Pass : g3_71p2.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71OK : groupPass (3,71,g3_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_71,List.all_append,g3_71p0Pass,g3_71p1Pass,g3_71p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p0Pass : g3_73p0.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p1Pass : g3_73p1.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p2Pass : g3_73p2.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73OK : groupPass (3,73,g3_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_73,List.all_append,g3_73p0Pass,g3_73p1Pass,g3_73p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79p0Pass : g3_79p0.all (rowPass 3 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79p1Pass : g3_79p1.all (rowPass 3 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79OK : groupPass (3,79,g3_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_79,List.all_append,g3_79p0Pass,g3_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83p0Pass : g3_83p0.all (rowPass 3 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83p1Pass : g3_83p1.all (rowPass 3 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83OK : groupPass (3,83,g3_83) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_83,List.all_append,g3_83p0Pass,g3_83p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89p0Pass : g3_89p0.all (rowPass 3 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89p1Pass : g3_89p1.all (rowPass 3 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89OK : groupPass (3,89,g3_89) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_89,List.all_append,g3_89p0Pass,g3_89p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97p0Pass : g3_97p0.all (rowPass 3 97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97p1Pass : g3_97p1.all (rowPass 3 97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97OK : groupPass (3,97,g3_97) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_97,List.all_append,g3_97p0Pass,g3_97p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101p0Pass : g3_101p0.all (rowPass 3 101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101p1Pass : g3_101p1.all (rowPass 3 101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101OK : groupPass (3,101,g3_101) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_101,List.all_append,g3_101p0Pass,g3_101p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103p0Pass : g3_103p0.all (rowPass 3 103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103p1Pass : g3_103p1.all (rowPass 3 103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103OK : groupPass (3,103,g3_103) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_103,List.all_append,g3_103p0Pass,g3_103p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107p0Pass : g3_107p0.all (rowPass 3 107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107p1Pass : g3_107p1.all (rowPass 3 107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107OK : groupPass (3,107,g3_107) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_107,List.all_append,g3_107p0Pass,g3_107p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109p0Pass : g3_109p0.all (rowPass 3 109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109p1Pass : g3_109p1.all (rowPass 3 109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109OK : groupPass (3,109,g3_109) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_109,List.all_append,g3_109p0Pass,g3_109p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_113OK : groupPass (3,113,g3_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_127OK : groupPass (3,127,g3_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_131OK : groupPass (3,131,g3_131) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_137OK : groupPass (3,137,g3_137) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_139OK : groupPass (3,139,g3_139) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_149OK : groupPass (3,149,g3_149) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_151OK : groupPass (3,151,g3_151) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p0Pass : g5_7p0.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p1Pass : g5_7p1.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p2Pass : g5_7p2.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p3Pass : g5_7p3.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p4Pass : g5_7p4.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p5Pass : g5_7p5.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7OK : groupPass (5,7,g5_7) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_7,List.all_append,g5_7p0Pass,g5_7p1Pass,g5_7p2Pass,g5_7p3Pass,g5_7p4Pass,g5_7p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p0Pass : g5_11p0.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p1Pass : g5_11p1.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p2Pass : g5_11p2.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p3Pass : g5_11p3.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p4Pass : g5_11p4.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p5Pass : g5_11p5.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11OK : groupPass (5,11,g5_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_11,List.all_append,g5_11p0Pass,g5_11p1Pass,g5_11p2Pass,g5_11p3Pass,g5_11p4Pass,g5_11p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p0Pass : g5_13p0.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p1Pass : g5_13p1.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p2Pass : g5_13p2.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p3Pass : g5_13p3.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p4Pass : g5_13p4.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13OK : groupPass (5,13,g5_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_13,List.all_append,g5_13p0Pass,g5_13p1Pass,g5_13p2Pass,g5_13p3Pass,g5_13p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p0Pass : g5_17p0.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p1Pass : g5_17p1.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p2Pass : g5_17p2.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p3Pass : g5_17p3.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p4Pass : g5_17p4.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17OK : groupPass (5,17,g5_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_17,List.all_append,g5_17p0Pass,g5_17p1Pass,g5_17p2Pass,g5_17p3Pass,g5_17p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p0Pass : g5_19p0.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p1Pass : g5_19p1.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p2Pass : g5_19p2.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p3Pass : g5_19p3.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p4Pass : g5_19p4.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19OK : groupPass (5,19,g5_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_19,List.all_append,g5_19p0Pass,g5_19p1Pass,g5_19p2Pass,g5_19p3Pass,g5_19p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p0Pass : g5_23p0.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p1Pass : g5_23p1.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p2Pass : g5_23p2.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p3Pass : g5_23p3.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23OK : groupPass (5,23,g5_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_23,List.all_append,g5_23p0Pass,g5_23p1Pass,g5_23p2Pass,g5_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p0Pass : g5_29p0.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p1Pass : g5_29p1.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p2Pass : g5_29p2.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p3Pass : g5_29p3.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29OK : groupPass (5,29,g5_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_29,List.all_append,g5_29p0Pass,g5_29p1Pass,g5_29p2Pass,g5_29p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p0Pass : g5_31p0.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p1Pass : g5_31p1.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p2Pass : g5_31p2.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p3Pass : g5_31p3.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31OK : groupPass (5,31,g5_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_31,List.all_append,g5_31p0Pass,g5_31p1Pass,g5_31p2Pass,g5_31p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p0Pass : g5_37p0.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p1Pass : g5_37p1.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p2Pass : g5_37p2.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37OK : groupPass (5,37,g5_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_37,List.all_append,g5_37p0Pass,g5_37p1Pass,g5_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p0Pass : g5_41p0.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p1Pass : g5_41p1.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p2Pass : g5_41p2.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41OK : groupPass (5,41,g5_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_41,List.all_append,g5_41p0Pass,g5_41p1Pass,g5_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p0Pass : g5_43p0.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p1Pass : g5_43p1.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p2Pass : g5_43p2.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43OK : groupPass (5,43,g5_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_43,List.all_append,g5_43p0Pass,g5_43p1Pass,g5_43p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p0Pass : g5_47p0.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p1Pass : g5_47p1.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p2Pass : g5_47p2.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47OK : groupPass (5,47,g5_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_47,List.all_append,g5_47p0Pass,g5_47p1Pass,g5_47p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p0Pass : g5_53p0.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p1Pass : g5_53p1.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p2Pass : g5_53p2.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53OK : groupPass (5,53,g5_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_53,List.all_append,g5_53p0Pass,g5_53p1Pass,g5_53p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p0Pass : g5_59p0.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p1Pass : g5_59p1.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p2Pass : g5_59p2.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59OK : groupPass (5,59,g5_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_59,List.all_append,g5_59p0Pass,g5_59p1Pass,g5_59p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61p0Pass : g5_61p0.all (rowPass 5 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61p1Pass : g5_61p1.all (rowPass 5 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61OK : groupPass (5,61,g5_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_61,List.all_append,g5_61p0Pass,g5_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67p0Pass : g5_67p0.all (rowPass 5 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67p1Pass : g5_67p1.all (rowPass 5 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67OK : groupPass (5,67,g5_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_67,List.all_append,g5_67p0Pass,g5_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71p0Pass : g5_71p0.all (rowPass 5 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71p1Pass : g5_71p1.all (rowPass 5 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71OK : groupPass (5,71,g5_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_71,List.all_append,g5_71p0Pass,g5_71p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73p0Pass : g5_73p0.all (rowPass 5 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73p1Pass : g5_73p1.all (rowPass 5 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73OK : groupPass (5,73,g5_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_73,List.all_append,g5_73p0Pass,g5_73p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79p0Pass : g5_79p0.all (rowPass 5 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79p1Pass : g5_79p1.all (rowPass 5 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79OK : groupPass (5,79,g5_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_79,List.all_append,g5_79p0Pass,g5_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83p0Pass : g5_83p0.all (rowPass 5 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83p1Pass : g5_83p1.all (rowPass 5 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83OK : groupPass (5,83,g5_83) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_83,List.all_append,g5_83p0Pass,g5_83p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89p0Pass : g5_89p0.all (rowPass 5 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89p1Pass : g5_89p1.all (rowPass 5 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89OK : groupPass (5,89,g5_89) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_89,List.all_append,g5_89p0Pass,g5_89p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_97OK : groupPass (5,97,g5_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_101OK : groupPass (5,101,g5_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_103OK : groupPass (5,103,g5_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_107OK : groupPass (5,107,g5_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_109OK : groupPass (5,109,g5_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_113OK : groupPass (5,113,g5_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_127OK : groupPass (5,127,g5_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_131OK : groupPass (5,131,g5_131) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_137OK : groupPass (5,137,g5_137) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p0Pass : g7_11p0.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p1Pass : g7_11p1.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p2Pass : g7_11p2.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p3Pass : g7_11p3.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p4Pass : g7_11p4.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11OK : groupPass (7,11,g7_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_11,List.all_append,g7_11p0Pass,g7_11p1Pass,g7_11p2Pass,g7_11p3Pass,g7_11p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p0Pass : g7_13p0.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p1Pass : g7_13p1.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p2Pass : g7_13p2.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p3Pass : g7_13p3.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p4Pass : g7_13p4.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13OK : groupPass (7,13,g7_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_13,List.all_append,g7_13p0Pass,g7_13p1Pass,g7_13p2Pass,g7_13p3Pass,g7_13p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p0Pass : g7_17p0.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p1Pass : g7_17p1.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p2Pass : g7_17p2.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p3Pass : g7_17p3.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17OK : groupPass (7,17,g7_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_17,List.all_append,g7_17p0Pass,g7_17p1Pass,g7_17p2Pass,g7_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p0Pass : g7_19p0.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p1Pass : g7_19p1.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p2Pass : g7_19p2.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p3Pass : g7_19p3.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19OK : groupPass (7,19,g7_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_19,List.all_append,g7_19p0Pass,g7_19p1Pass,g7_19p2Pass,g7_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p0Pass : g7_23p0.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p1Pass : g7_23p1.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p2Pass : g7_23p2.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p3Pass : g7_23p3.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23OK : groupPass (7,23,g7_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_23,List.all_append,g7_23p0Pass,g7_23p1Pass,g7_23p2Pass,g7_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p0Pass : g7_29p0.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p1Pass : g7_29p1.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p2Pass : g7_29p2.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p3Pass : g7_29p3.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29OK : groupPass (7,29,g7_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_29,List.all_append,g7_29p0Pass,g7_29p1Pass,g7_29p2Pass,g7_29p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p0Pass : g7_31p0.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p1Pass : g7_31p1.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p2Pass : g7_31p2.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31OK : groupPass (7,31,g7_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_31,List.all_append,g7_31p0Pass,g7_31p1Pass,g7_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p0Pass : g7_37p0.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p1Pass : g7_37p1.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p2Pass : g7_37p2.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37OK : groupPass (7,37,g7_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_37,List.all_append,g7_37p0Pass,g7_37p1Pass,g7_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p0Pass : g7_41p0.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p1Pass : g7_41p1.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p2Pass : g7_41p2.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41OK : groupPass (7,41,g7_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_41,List.all_append,g7_41p0Pass,g7_41p1Pass,g7_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p0Pass : g7_43p0.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p1Pass : g7_43p1.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p2Pass : g7_43p2.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43OK : groupPass (7,43,g7_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_43,List.all_append,g7_43p0Pass,g7_43p1Pass,g7_43p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p0Pass : g7_47p0.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p1Pass : g7_47p1.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p2Pass : g7_47p2.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47OK : groupPass (7,47,g7_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_47,List.all_append,g7_47p0Pass,g7_47p1Pass,g7_47p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53p0Pass : g7_53p0.all (rowPass 7 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53p1Pass : g7_53p1.all (rowPass 7 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53OK : groupPass (7,53,g7_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_53,List.all_append,g7_53p0Pass,g7_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59p0Pass : g7_59p0.all (rowPass 7 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59p1Pass : g7_59p1.all (rowPass 7 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59OK : groupPass (7,59,g7_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_59,List.all_append,g7_59p0Pass,g7_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61p0Pass : g7_61p0.all (rowPass 7 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61p1Pass : g7_61p1.all (rowPass 7 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61OK : groupPass (7,61,g7_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_61,List.all_append,g7_61p0Pass,g7_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67p0Pass : g7_67p0.all (rowPass 7 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67p1Pass : g7_67p1.all (rowPass 7 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67OK : groupPass (7,67,g7_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_67,List.all_append,g7_67p0Pass,g7_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71p0Pass : g7_71p0.all (rowPass 7 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71p1Pass : g7_71p1.all (rowPass 7 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71OK : groupPass (7,71,g7_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_71,List.all_append,g7_71p0Pass,g7_71p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73p0Pass : g7_73p0.all (rowPass 7 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73p1Pass : g7_73p1.all (rowPass 7 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73OK : groupPass (7,73,g7_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_73,List.all_append,g7_73p0Pass,g7_73p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79p0Pass : g7_79p0.all (rowPass 7 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79p1Pass : g7_79p1.all (rowPass 7 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79OK : groupPass (7,79,g7_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_79,List.all_append,g7_79p0Pass,g7_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_83OK : groupPass (7,83,g7_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_89OK : groupPass (7,89,g7_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_97OK : groupPass (7,97,g7_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_101OK : groupPass (7,101,g7_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_103OK : groupPass (7,103,g7_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_107OK : groupPass (7,107,g7_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_109OK : groupPass (7,109,g7_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_113OK : groupPass (7,113,g7_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_127OK : groupPass (7,127,g7_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p0Pass : g11_13p0.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p1Pass : g11_13p1.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p2Pass : g11_13p2.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p3Pass : g11_13p3.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13OK : groupPass (11,13,g11_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_13,List.all_append,g11_13p0Pass,g11_13p1Pass,g11_13p2Pass,g11_13p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p0Pass : g11_17p0.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p1Pass : g11_17p1.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p2Pass : g11_17p2.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p3Pass : g11_17p3.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17OK : groupPass (11,17,g11_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_17,List.all_append,g11_17p0Pass,g11_17p1Pass,g11_17p2Pass,g11_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p0Pass : g11_19p0.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p1Pass : g11_19p1.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p2Pass : g11_19p2.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p3Pass : g11_19p3.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19OK : groupPass (11,19,g11_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_19,List.all_append,g11_19p0Pass,g11_19p1Pass,g11_19p2Pass,g11_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p0Pass : g11_23p0.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p1Pass : g11_23p1.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p2Pass : g11_23p2.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p3Pass : g11_23p3.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23OK : groupPass (11,23,g11_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_23,List.all_append,g11_23p0Pass,g11_23p1Pass,g11_23p2Pass,g11_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p0Pass : g11_29p0.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p1Pass : g11_29p1.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p2Pass : g11_29p2.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29OK : groupPass (11,29,g11_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_29,List.all_append,g11_29p0Pass,g11_29p1Pass,g11_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p0Pass : g11_31p0.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p1Pass : g11_31p1.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p2Pass : g11_31p2.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31OK : groupPass (11,31,g11_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_31,List.all_append,g11_31p0Pass,g11_31p1Pass,g11_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p0Pass : g11_37p0.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p1Pass : g11_37p1.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p2Pass : g11_37p2.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37OK : groupPass (11,37,g11_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_37,List.all_append,g11_37p0Pass,g11_37p1Pass,g11_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p0Pass : g11_41p0.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p1Pass : g11_41p1.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p2Pass : g11_41p2.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41OK : groupPass (11,41,g11_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_41,List.all_append,g11_41p0Pass,g11_41p1Pass,g11_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43p0Pass : g11_43p0.all (rowPass 11 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43p1Pass : g11_43p1.all (rowPass 11 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43OK : groupPass (11,43,g11_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_43,List.all_append,g11_43p0Pass,g11_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47p0Pass : g11_47p0.all (rowPass 11 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47p1Pass : g11_47p1.all (rowPass 11 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47OK : groupPass (11,47,g11_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_47,List.all_append,g11_47p0Pass,g11_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53p0Pass : g11_53p0.all (rowPass 11 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53p1Pass : g11_53p1.all (rowPass 11 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53OK : groupPass (11,53,g11_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_53,List.all_append,g11_53p0Pass,g11_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59p0Pass : g11_59p0.all (rowPass 11 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59p1Pass : g11_59p1.all (rowPass 11 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59OK : groupPass (11,59,g11_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_59,List.all_append,g11_59p0Pass,g11_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61p0Pass : g11_61p0.all (rowPass 11 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61p1Pass : g11_61p1.all (rowPass 11 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61OK : groupPass (11,61,g11_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_61,List.all_append,g11_61p0Pass,g11_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67p0Pass : g11_67p0.all (rowPass 11 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67p1Pass : g11_67p1.all (rowPass 11 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67OK : groupPass (11,67,g11_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_67,List.all_append,g11_67p0Pass,g11_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_71OK : groupPass (11,71,g11_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_73OK : groupPass (11,73,g11_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_79OK : groupPass (11,79,g11_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_83OK : groupPass (11,83,g11_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_89OK : groupPass (11,89,g11_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_97OK : groupPass (11,97,g11_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_101OK : groupPass (11,101,g11_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_103OK : groupPass (11,103,g11_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_107OK : groupPass (11,107,g11_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_109OK : groupPass (11,109,g11_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p0Pass : g13_17p0.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p1Pass : g13_17p1.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p2Pass : g13_17p2.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p3Pass : g13_17p3.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17OK : groupPass (13,17,g13_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_17,List.all_append,g13_17p0Pass,g13_17p1Pass,g13_17p2Pass,g13_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p0Pass : g13_19p0.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p1Pass : g13_19p1.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p2Pass : g13_19p2.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p3Pass : g13_19p3.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19OK : groupPass (13,19,g13_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_19,List.all_append,g13_19p0Pass,g13_19p1Pass,g13_19p2Pass,g13_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p0Pass : g13_23p0.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p1Pass : g13_23p1.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p2Pass : g13_23p2.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23OK : groupPass (13,23,g13_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_23,List.all_append,g13_23p0Pass,g13_23p1Pass,g13_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p0Pass : g13_29p0.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p1Pass : g13_29p1.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p2Pass : g13_29p2.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29OK : groupPass (13,29,g13_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_29,List.all_append,g13_29p0Pass,g13_29p1Pass,g13_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p0Pass : g13_31p0.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p1Pass : g13_31p1.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p2Pass : g13_31p2.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31OK : groupPass (13,31,g13_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_31,List.all_append,g13_31p0Pass,g13_31p1Pass,g13_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p0Pass : g13_37p0.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p1Pass : g13_37p1.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p2Pass : g13_37p2.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37OK : groupPass (13,37,g13_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_37,List.all_append,g13_37p0Pass,g13_37p1Pass,g13_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41p0Pass : g13_41p0.all (rowPass 13 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41p1Pass : g13_41p1.all (rowPass 13 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41OK : groupPass (13,41,g13_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_41,List.all_append,g13_41p0Pass,g13_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43p0Pass : g13_43p0.all (rowPass 13 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43p1Pass : g13_43p1.all (rowPass 13 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43OK : groupPass (13,43,g13_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_43,List.all_append,g13_43p0Pass,g13_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47p0Pass : g13_47p0.all (rowPass 13 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47p1Pass : g13_47p1.all (rowPass 13 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47OK : groupPass (13,47,g13_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_47,List.all_append,g13_47p0Pass,g13_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53p0Pass : g13_53p0.all (rowPass 13 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53p1Pass : g13_53p1.all (rowPass 13 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53OK : groupPass (13,53,g13_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_53,List.all_append,g13_53p0Pass,g13_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59p0Pass : g13_59p0.all (rowPass 13 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59p1Pass : g13_59p1.all (rowPass 13 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59OK : groupPass (13,59,g13_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_59,List.all_append,g13_59p0Pass,g13_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61p0Pass : g13_61p0.all (rowPass 13 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61p1Pass : g13_61p1.all (rowPass 13 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61OK : groupPass (13,61,g13_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_61,List.all_append,g13_61p0Pass,g13_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67p0Pass : g13_67p0.all (rowPass 13 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67p1Pass : g13_67p1.all (rowPass 13 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67OK : groupPass (13,67,g13_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_67,List.all_append,g13_67p0Pass,g13_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_71OK : groupPass (13,71,g13_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_73OK : groupPass (13,73,g13_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_79OK : groupPass (13,79,g13_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_83OK : groupPass (13,83,g13_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_89OK : groupPass (13,89,g13_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_97OK : groupPass (13,97,g13_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_101OK : groupPass (13,101,g13_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_103OK : groupPass (13,103,g13_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_107OK : groupPass (13,107,g13_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p0Pass : g17_19p0.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p1Pass : g17_19p1.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p2Pass : g17_19p2.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19OK : groupPass (17,19,g17_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_19,List.all_append,g17_19p0Pass,g17_19p1Pass,g17_19p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p0Pass : g17_23p0.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p1Pass : g17_23p1.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p2Pass : g17_23p2.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23OK : groupPass (17,23,g17_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_23,List.all_append,g17_23p0Pass,g17_23p1Pass,g17_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p0Pass : g17_29p0.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p1Pass : g17_29p1.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p2Pass : g17_29p2.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29OK : groupPass (17,29,g17_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_29,List.all_append,g17_29p0Pass,g17_29p1Pass,g17_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p0Pass : g17_31p0.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p1Pass : g17_31p1.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p2Pass : g17_31p2.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31OK : groupPass (17,31,g17_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_31,List.all_append,g17_31p0Pass,g17_31p1Pass,g17_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37p0Pass : g17_37p0.all (rowPass 17 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37p1Pass : g17_37p1.all (rowPass 17 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37OK : groupPass (17,37,g17_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_37,List.all_append,g17_37p0Pass,g17_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41p0Pass : g17_41p0.all (rowPass 17 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41p1Pass : g17_41p1.all (rowPass 17 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41OK : groupPass (17,41,g17_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_41,List.all_append,g17_41p0Pass,g17_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43p0Pass : g17_43p0.all (rowPass 17 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43p1Pass : g17_43p1.all (rowPass 17 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43OK : groupPass (17,43,g17_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_43,List.all_append,g17_43p0Pass,g17_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47p0Pass : g17_47p0.all (rowPass 17 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47p1Pass : g17_47p1.all (rowPass 17 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47OK : groupPass (17,47,g17_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_47,List.all_append,g17_47p0Pass,g17_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53p0Pass : g17_53p0.all (rowPass 17 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53p1Pass : g17_53p1.all (rowPass 17 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53OK : groupPass (17,53,g17_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_53,List.all_append,g17_53p0Pass,g17_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59p0Pass : g17_59p0.all (rowPass 17 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59p1Pass : g17_59p1.all (rowPass 17 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59OK : groupPass (17,59,g17_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_59,List.all_append,g17_59p0Pass,g17_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_61OK : groupPass (17,61,g17_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_67OK : groupPass (17,67,g17_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_71OK : groupPass (17,71,g17_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_73OK : groupPass (17,73,g17_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_79OK : groupPass (17,79,g17_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_83OK : groupPass (17,83,g17_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_89OK : groupPass (17,89,g17_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_97OK : groupPass (17,97,g17_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_101OK : groupPass (17,101,g17_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p0Pass : g19_23p0.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p1Pass : g19_23p1.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p2Pass : g19_23p2.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23OK : groupPass (19,23,g19_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_23,List.all_append,g19_23p0Pass,g19_23p1Pass,g19_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p0Pass : g19_29p0.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p1Pass : g19_29p1.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p2Pass : g19_29p2.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29OK : groupPass (19,29,g19_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_29,List.all_append,g19_29p0Pass,g19_29p1Pass,g19_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31p0Pass : g19_31p0.all (rowPass 19 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31p1Pass : g19_31p1.all (rowPass 19 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31OK : groupPass (19,31,g19_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_31,List.all_append,g19_31p0Pass,g19_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37p0Pass : g19_37p0.all (rowPass 19 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37p1Pass : g19_37p1.all (rowPass 19 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37OK : groupPass (19,37,g19_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_37,List.all_append,g19_37p0Pass,g19_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41p0Pass : g19_41p0.all (rowPass 19 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41p1Pass : g19_41p1.all (rowPass 19 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41OK : groupPass (19,41,g19_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_41,List.all_append,g19_41p0Pass,g19_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43p0Pass : g19_43p0.all (rowPass 19 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43p1Pass : g19_43p1.all (rowPass 19 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43OK : groupPass (19,43,g19_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_43,List.all_append,g19_43p0Pass,g19_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47p0Pass : g19_47p0.all (rowPass 19 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47p1Pass : g19_47p1.all (rowPass 19 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47OK : groupPass (19,47,g19_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_47,List.all_append,g19_47p0Pass,g19_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53p0Pass : g19_53p0.all (rowPass 19 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53p1Pass : g19_53p1.all (rowPass 19 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53OK : groupPass (19,53,g19_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_53,List.all_append,g19_53p0Pass,g19_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59p0Pass : g19_59p0.all (rowPass 19 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59p1Pass : g19_59p1.all (rowPass 19 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59OK : groupPass (19,59,g19_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_59,List.all_append,g19_59p0Pass,g19_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_61OK : groupPass (19,61,g19_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_67OK : groupPass (19,67,g19_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_71OK : groupPass (19,71,g19_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_73OK : groupPass (19,73,g19_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_79OK : groupPass (19,79,g19_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_83OK : groupPass (19,83,g19_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_89OK : groupPass (19,89,g19_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_97OK : groupPass (19,97,g19_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29p0Pass : g23_29p0.all (rowPass 23 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29p1Pass : g23_29p1.all (rowPass 23 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29OK : groupPass (23,29,g23_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_29,List.all_append,g23_29p0Pass,g23_29p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31p0Pass : g23_31p0.all (rowPass 23 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31p1Pass : g23_31p1.all (rowPass 23 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31OK : groupPass (23,31,g23_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_31,List.all_append,g23_31p0Pass,g23_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37p0Pass : g23_37p0.all (rowPass 23 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37p1Pass : g23_37p1.all (rowPass 23 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37OK : groupPass (23,37,g23_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_37,List.all_append,g23_37p0Pass,g23_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41p0Pass : g23_41p0.all (rowPass 23 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41p1Pass : g23_41p1.all (rowPass 23 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41OK : groupPass (23,41,g23_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_41,List.all_append,g23_41p0Pass,g23_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43p0Pass : g23_43p0.all (rowPass 23 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43p1Pass : g23_43p1.all (rowPass 23 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43OK : groupPass (23,43,g23_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_43,List.all_append,g23_43p0Pass,g23_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47p0Pass : g23_47p0.all (rowPass 23 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47p1Pass : g23_47p1.all (rowPass 23 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47OK : groupPass (23,47,g23_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_47,List.all_append,g23_47p0Pass,g23_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53p0Pass : g23_53p0.all (rowPass 23 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53p1Pass : g23_53p1.all (rowPass 23 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53OK : groupPass (23,53,g23_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_53,List.all_append,g23_53p0Pass,g23_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59p0Pass : g23_59p0.all (rowPass 23 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59p1Pass : g23_59p1.all (rowPass 23 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59OK : groupPass (23,59,g23_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_59,List.all_append,g23_59p0Pass,g23_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_61OK : groupPass (23,61,g23_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_67OK : groupPass (23,67,g23_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_71OK : groupPass (23,71,g23_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_73OK : groupPass (23,73,g23_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_79OK : groupPass (23,79,g23_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_83OK : groupPass (23,83,g23_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_89OK : groupPass (23,89,g23_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31p0Pass : g29_31p0.all (rowPass 29 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31p1Pass : g29_31p1.all (rowPass 29 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31OK : groupPass (29,31,g29_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_31,List.all_append,g29_31p0Pass,g29_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37p0Pass : g29_37p0.all (rowPass 29 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37p1Pass : g29_37p1.all (rowPass 29 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37OK : groupPass (29,37,g29_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_37,List.all_append,g29_37p0Pass,g29_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41p0Pass : g29_41p0.all (rowPass 29 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41p1Pass : g29_41p1.all (rowPass 29 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41OK : groupPass (29,41,g29_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_41,List.all_append,g29_41p0Pass,g29_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43p0Pass : g29_43p0.all (rowPass 29 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43p1Pass : g29_43p1.all (rowPass 29 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43OK : groupPass (29,43,g29_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_43,List.all_append,g29_43p0Pass,g29_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47p0Pass : g29_47p0.all (rowPass 29 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47p1Pass : g29_47p1.all (rowPass 29 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47OK : groupPass (29,47,g29_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_47,List.all_append,g29_47p0Pass,g29_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53p0Pass : g29_53p0.all (rowPass 29 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53p1Pass : g29_53p1.all (rowPass 29 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53OK : groupPass (29,53,g29_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_53,List.all_append,g29_53p0Pass,g29_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_59OK : groupPass (29,59,g29_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_61OK : groupPass (29,61,g29_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_67OK : groupPass (29,67,g29_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_71OK : groupPass (29,71,g29_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_73OK : groupPass (29,73,g29_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_79OK : groupPass (29,79,g29_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_83OK : groupPass (29,83,g29_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37p0Pass : g31_37p0.all (rowPass 31 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37p1Pass : g31_37p1.all (rowPass 31 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37OK : groupPass (31,37,g31_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_37,List.all_append,g31_37p0Pass,g31_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41p0Pass : g31_41p0.all (rowPass 31 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41p1Pass : g31_41p1.all (rowPass 31 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41OK : groupPass (31,41,g31_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_41,List.all_append,g31_41p0Pass,g31_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43p0Pass : g31_43p0.all (rowPass 31 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43p1Pass : g31_43p1.all (rowPass 31 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43OK : groupPass (31,43,g31_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_43,List.all_append,g31_43p0Pass,g31_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47p0Pass : g31_47p0.all (rowPass 31 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47p1Pass : g31_47p1.all (rowPass 31 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47OK : groupPass (31,47,g31_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_47,List.all_append,g31_47p0Pass,g31_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_53OK : groupPass (31,53,g31_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_59OK : groupPass (31,59,g31_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_61OK : groupPass (31,61,g31_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_67OK : groupPass (31,67,g31_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_71OK : groupPass (31,71,g31_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_73OK : groupPass (31,73,g31_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_79OK : groupPass (31,79,g31_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_83OK : groupPass (31,83,g31_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41p0Pass : g37_41p0.all (rowPass 37 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41p1Pass : g37_41p1.all (rowPass 37 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41OK : groupPass (37,41,g37_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g37_41,List.all_append,g37_41p0Pass,g37_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43p0Pass : g37_43p0.all (rowPass 37 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43p1Pass : g37_43p1.all (rowPass 37 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43OK : groupPass (37,43,g37_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g37_43,List.all_append,g37_43p0Pass,g37_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_47OK : groupPass (37,47,g37_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_53OK : groupPass (37,53,g37_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_59OK : groupPass (37,59,g37_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_61OK : groupPass (37,61,g37_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_67OK : groupPass (37,67,g37_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_71OK : groupPass (37,71,g37_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_73OK : groupPass (37,73,g37_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_79OK : groupPass (37,79,g37_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43p0Pass : g41_43p0.all (rowPass 41 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43p1Pass : g41_43p1.all (rowPass 41 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43OK : groupPass (41,43,g41_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g41_43,List.all_append,g41_43p0Pass,g41_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_47OK : groupPass (41,47,g41_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_53OK : groupPass (41,53,g41_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_59OK : groupPass (41,59,g41_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_61OK : groupPass (41,61,g41_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_67OK : groupPass (41,67,g41_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_71OK : groupPass (41,71,g41_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_73OK : groupPass (41,73,g41_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_79OK : groupPass (41,79,g41_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_47OK : groupPass (43,47,g43_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_53OK : groupPass (43,53,g43_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_59OK : groupPass (43,59,g43_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_61OK : groupPass (43,61,g43_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_67OK : groupPass (43,67,g43_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_71OK : groupPass (43,71,g43_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_73OK : groupPass (43,73,g43_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_79OK : groupPass (43,79,g43_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_53OK : groupPass (47,53,g47_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_59OK : groupPass (47,59,g47_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_61OK : groupPass (47,61,g47_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_67OK : groupPass (47,67,g47_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_71OK : groupPass (47,71,g47_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_73OK : groupPass (47,73,g47_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_59OK : groupPass (53,59,g53_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_61OK : groupPass (53,61,g53_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_67OK : groupPass (53,67,g53_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_71OK : groupPass (53,71,g53_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_73OK : groupPass (53,73,g53_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_61OK : groupPass (59,61,g59_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_67OK : groupPass (59,67,g59_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_71OK : groupPass (59,71,g59_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g61_67OK : groupPass (61,67,g61_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g61_71OK : groupPass (61,71,g61_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g67_71OK : groupPass (67,71,g67_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem allPrefixes :
    entries.map (fun g => (g.1,g.2.1)) = leftPairs := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem checkedEntries : entries.all groupPass = true := by
  simp only [entries,List.all_cons,List.all_nil,Bool.true_and,g3_5OK,g3_7OK,g3_11OK,g3_13OK,g3_17OK,g3_19OK,g3_23OK,g3_29OK,g3_31OK,g3_37OK,g3_41OK,g3_43OK,g3_47OK,g3_53OK,g3_59OK,g3_61OK,g3_67OK,g3_71OK,g3_73OK,g3_79OK,g3_83OK,g3_89OK,g3_97OK,g3_101OK,g3_103OK,g3_107OK,g3_109OK,g3_113OK,g3_127OK,g3_131OK,g3_137OK,g3_139OK,g3_149OK,g3_151OK,g5_7OK,g5_11OK,g5_13OK,g5_17OK,g5_19OK,g5_23OK,g5_29OK,g5_31OK,g5_37OK,g5_41OK,g5_43OK,g5_47OK,g5_53OK,g5_59OK,g5_61OK,g5_67OK,g5_71OK,g5_73OK,g5_79OK,g5_83OK,g5_89OK,g5_97OK,g5_101OK,g5_103OK,g5_107OK,g5_109OK,g5_113OK,g5_127OK,g5_131OK,g5_137OK,g7_11OK,g7_13OK,g7_17OK,g7_19OK,g7_23OK,g7_29OK,g7_31OK,g7_37OK,g7_41OK,g7_43OK,g7_47OK,g7_53OK,g7_59OK,g7_61OK,g7_67OK,g7_71OK,g7_73OK,g7_79OK,g7_83OK,g7_89OK,g7_97OK,g7_101OK,g7_103OK,g7_107OK,g7_109OK,g7_113OK,g7_127OK,g11_13OK,g11_17OK,g11_19OK,g11_23OK,g11_29OK,g11_31OK,g11_37OK,g11_41OK,g11_43OK,g11_47OK,g11_53OK,g11_59OK,g11_61OK,g11_67OK,g11_71OK,g11_73OK,g11_79OK,g11_83OK,g11_89OK,g11_97OK,g11_101OK,g11_103OK,g11_107OK,g11_109OK,g13_17OK,g13_19OK,g13_23OK,g13_29OK,g13_31OK,g13_37OK,g13_41OK,g13_43OK,g13_47OK,g13_53OK,g13_59OK,g13_61OK,g13_67OK,g13_71OK,g13_73OK,g13_79OK,g13_83OK,g13_89OK,g13_97OK,g13_101OK,g13_103OK,g13_107OK,g17_19OK,g17_23OK,g17_29OK,g17_31OK,g17_37OK,g17_41OK,g17_43OK,g17_47OK,g17_53OK,g17_59OK,g17_61OK,g17_67OK,g17_71OK,g17_73OK,g17_79OK,g17_83OK,g17_89OK,g17_97OK,g17_101OK,g19_23OK,g19_29OK,g19_31OK,g19_37OK,g19_41OK,g19_43OK,g19_47OK,g19_53OK,g19_59OK,g19_61OK,g19_67OK,g19_71OK,g19_73OK,g19_79OK,g19_83OK,g19_89OK,g19_97OK,g23_29OK,g23_31OK,g23_37OK,g23_41OK,g23_43OK,g23_47OK,g23_53OK,g23_59OK,g23_61OK,g23_67OK,g23_71OK,g23_73OK,g23_79OK,g23_83OK,g23_89OK,g29_31OK,g29_37OK,g29_41OK,g29_43OK,g29_47OK,g29_53OK,g29_59OK,g29_61OK,g29_67OK,g29_71OK,g29_73OK,g29_79OK,g29_83OK,g31_37OK,g31_41OK,g31_43OK,g31_47OK,g31_53OK,g31_59OK,g31_61OK,g31_67OK,g31_71OK,g31_73OK,g31_79OK,g31_83OK,g37_41OK,g37_43OK,g37_47OK,g37_53OK,g37_59OK,g37_61OK,g37_67OK,g37_71OK,g37_73OK,g37_79OK,g41_43OK,g41_47OK,g41_53OK,g41_59OK,g41_61OK,g41_67OK,g41_71OK,g41_73OK,g41_79OK,g43_47OK,g43_53OK,g43_59OK,g43_61OK,g43_67OK,g43_71OK,g43_73OK,g43_79OK,g47_53OK,g47_59OK,g47_61OK,g47_67OK,g47_71OK,g47_73OK,g53_59OK,g53_61OK,g53_67OK,g53_71OK,g53_73OK,g59_61OK,g59_67OK,g59_71OK,g61_67OK,g61_71OK,g67_71OK]
private theorem allTriples {a b c r q : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (rp : r.Prime) (qp : q.Prime) (lo : 3≤a) (ab : a<b) (bc : b<c) (cr : c<r) (rq : r<q)
    (bound : a*b*c*r*q≤2000000000) :
    ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2≤t ∧ t≤229 ∧ t<d+e ∧ t∣d+e := by
  have b5 : 5≤b := by
    by_contra! h; have hb : b=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (hb ▸ pb)
  have c7 : 7≤c := by
    by_contra! h; have hc : c=6 := by omega
    exact (by decide : ¬Nat.Prime 6) (hc ▸ pc)
  have abc0 : 0<a*b*c := by positivity
  have ab15 : 15≤a*b := Nat.mul_le_mul lo b5
  have bcube : a*b*c^3≤2000000000 := by
    have hrq := Nat.mul_le_mul (Nat.le_of_lt cr) (Nat.le_of_lt (lt_trans cr rq))
    have h := Nat.mul_le_mul_left (a*b*c) hrq
    nlinarith only [h,bound]
  have bquart : a*b^4≤2000000000 := by
    have hb := Nat.pow_le_pow_left (Nat.le_of_lt bc) 3
    have he := Nat.mul_le_mul_left (a*b) hb
    nlinarith only [he,bcube]
  have cmax : c<512 := by
    by_contra! hh
    have big := Nat.mul_le_mul ab15 (Nat.pow_le_pow_left hh 3)
    omega
  have amem := prime_mem lo (by omega : a<512) pa
  have bmem := prime_mem (by omega : 3≤b) (by omega : b<512) pb
  have cmem : c ∈ rightPrimes a b := List.mem_filter.mpr
    ⟨prime_mem (by omega) cmax pc,decide_eq_true ⟨bc,bcube⟩⟩
  have pairmem : (a,b) ∈ leftPairs := by
    apply List.mem_flatMap.mpr
    refine ⟨a,amem,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bmem,?_⟩,rfl⟩⟩
    simp [ab,bquart,show rightPrimes a b ≠ [] by
      intro e; rw [e] at cmem; exact List.not_mem_nil cmem]
  rw [← allPrefixes] at pairmem
  obtain ⟨⟨u,v,rows⟩,hg,eq⟩ := List.mem_map.mp pairmem
  change (u,v)=(a,b) at eq
  cases eq
  have hh := List.all_eq_true.mp checkedEntries _ hg
  obtain ⟨cs,certs⟩ := Bool.and_eq_true_iff.mp hh
  have cov : rows.map Prod.fst=rightPrimes a b := eq_of_beq cs
  rw [← cov] at cmem
  obtain ⟨⟨w,sel,xs⟩,hr,heq⟩ := List.mem_map.mp cmem
  change w=c at heq
  subst w
  have checked : tripleCheck a b c sel xs = true := List.all_eq_true.mp certs _ hr
  have low := Nat.mul_le_mul (Nat.mul_le_mul ab15 c7)
    (Nat.mul_le_mul (show 8≤r by omega) (show 9≤q by omega))
  have size : 229^2 < 4*(2*(a*b*c*r*q)) := by nlinarith only [low]
  exact triple_sound rp qp cr rq abc0 bound size checked

theorem solve : type_of% @OMA.S_oeis_a128276.main := by
  apply A128276Factorization.main
  · intro r q rp qp hr hq bound
    have h := allTriples (a:=3) (b:=5) (c:=7) (by decide) (by decide) (by decide)
      rp qp (by decide) (by decide) (by decide) hr hq bound
    rw [show 2*(3*5*7*r*q)=210*r*q by ring] at h
    exact h
  · intro a b c r q pa pb pc pr pq ha hab hbc hcr hrq _ bound
    exact allTriples pa pb pc pr pq ha hab hbc hcr hrq bound

end ThreePrimeSieve

theorem OMA.solution : type_of% @OMA.S_oeis_a128276.main := ThreePrimeSieve.solve
