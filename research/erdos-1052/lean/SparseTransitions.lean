import SparseState

/-! Computable enumeration of the next small simple prime, with explicit
divisor witnesses for every composite omitted by the certificate. -/
namespace UnitaryResearch.SparseTransitions
open Finset UnitaryResearch.PrimeForest UnitaryResearch.PrimePowerBranch
open UnitaryResearch.SparseState UnitaryResearch.SparseKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)
set_option maxHeartbeats 1000000

def newFree (q : ℕ) (F : List ℕ) := q :: F.filter (fun c => decide (¬c∣q+1))

theorem descend {n : ℕ} (h : TestFamily n) {A F : List ℕ} {t q : ℕ} (st : State n A F t)
    (mem : q∈simple n \ A.toFinset) (least : ∀ u ∈ simple n \ A.toFinset, q≤u) :
    State n (q::A) (newFree q F) (q+1) := by
  classical
  have qs := (mem_sdiff.mp mem).1
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.toFinset_cons,Finset.insert_subset_iff] using And.intro qs st.subset
  · intro c hc
    simp only [newFree,List.toFinset_cons,mem_insert,List.mem_toFinset,List.mem_filter,
      decide_eq_true_eq] at hc ⊢
    rcases hc with rfl|⟨cf,_⟩
    · exact Or.inl rfl
    · exact Or.inr (List.mem_toFinset.mp (st.available (List.mem_toFinset.mpr cf)))
  · intro u hu c hc d
    obtain ⟨us,out⟩ := mem_sdiff.mp hu
    simp only [List.toFinset_cons,mem_insert,not_or] at out
    have old := mem_sdiff.mpr ⟨us,out.2⟩
    simp only [List.toFinset_cons,mem_insert] at hc
    rcases hc with rfl|ca
    · simp [newFree]
    · have cf := st.unused u old c ca d
      have good : ¬c∣q+1 := fun bad => out.1 (no_collision h.1 (st.subset ca) us qs d bad)
      simp only [newFree,List.toFinset_cons,mem_insert,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact Or.inr ⟨List.mem_toFinset.mp cf,good⟩
  · intro u hu
    obtain ⟨us,out⟩ := mem_sdiff.mp hu
    simp only [List.toFinset_cons,mem_insert,not_or] at out
    have le := least u (mem_sdiff.mpr ⟨us,out.2⟩)
    omega

def products : List ℕ → List ℕ
  | [] => [1]
  | c::cs => let rest := products cs; rest ++ rest.map (fun x => c*x)

private theorem product_mem (F : List ℕ) (C : Finset ℕ) (sub : C⊆F.toFinset) :
    (∏ r ∈ C,r) ∈ products F := by
  induction F generalizing C with
  | nil =>
    have emp : C=∅ := by simpa using sub
    simp [emp,products]
  | cons c F ih =>
    rw [List.toFinset_cons] at sub
    if hc : c∈C then
      have smaller : C.erase c ⊆ F.toFinset := by
        intro p hp
        have x := sub (mem_of_mem_erase hp)
        exact (mem_insert.mp x).resolve_left (ne_of_mem_erase hp)
      have mem := ih (C.erase c) smaller
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,mem,Finset.mul_prod_erase C (fun r : ℕ => r) hc⟩
    else
      have smaller : C ⊆ F.toFinset := by
        intro p hp
        exact (mem_insert.mp (sub hp)).resolve_left (fun e => hc (e ▸ hp))
      exact List.mem_append_left _ (ih C smaller)

def nexts (F : List ℕ) (t H M : ℕ) : List ℕ :=
  (products F).flatMap (fun d => ((List.range M).filter (fun v =>
    decide (0<v ∧ t<2^v*d ∧ 2^v*d≤H))).map (fun v => 2^v*d-1))

theorem enumerated {n : ℕ} (h : TestFamily n) {A F : List ℕ} {t H M q : ℕ} (st : State n A F t)
    (mem : q∈simple n \ A.toFinset) (least : ∀ u ∈ simple n \ A.toFinset, q≤u)
    (qh : q<H) (high : H≤cutoff) (log : H<2^M) : q∈nexts F t H M := by
  classical
  have qs := (mem_sdiff.mp mem).1
  obtain ⟨os,oneq⟩ := mem_filter.mp qs
  have qpf := mem_of_mem_erase os
  have qpr := Nat.prime_of_mem_primeFactors qpf
  have q2 := ne_of_mem_erase os
  have odd : 2∣q+1 := by rcases qpr.eq_two_or_odd with he|ho <;> omega
  have pos : q+1≠0 := by omega
  let D := (q+1).primeFactors.erase 2
  have rule (p) (hp : p∈D) : p∈F.toFinset ∧ (q+1).factorization p=1 := by
    have pf := mem_of_mem_erase hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have n2 := ne_of_mem_erase hp
    have div := Nat.dvd_of_mem_primeFactors pf
    have jump := two_mul_le pr n2 qpr q2 div
    have d := UnitaryResearch.SieveConstraints.shifted_component_dvd h.1 qpf
    rw [oneq,pow_one,add_comm] at d
    have dn := (pr.dvd_mul.mp (div.trans d)).resolve_left (fun bad => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp bad))
    have ppf := Nat.mem_primeFactors.mpr ⟨pr,dn,h.1.2.ne'⟩
    have epos := fact_pos ppf
    have p2 := pr.two_le
    have low : p<q := by omega
    have onep : n.factorization p=1 := by
      by_contra different
      have rep : p∈repeatedOdd n := mem_filter.mpr ⟨ppf,n2,by omega⟩
      have := big_repeat h rep
      omega
    have ps : p∈simple n := mem_filter.mpr ⟨mem_erase.mpr ⟨n2,ppf⟩,onep⟩
    have pa : p∈A.toFinset := by
      by_contra out
      exact (Nat.not_le_of_gt low) (least p (mem_sdiff.mpr ⟨ps,out⟩))
    have budget := UnitaryResearch.SieveConstraints.oversized_shift h.1 pr n2 qpf oneq
    rw [onep] at budget
    have lower := fact_pos pf
    exact ⟨st.unused q mem p pa div,by
      by_contra ne
      exact budget ((pr.pow_dvd_iff_le_factorization pos).mpr (by omega))⟩
  let v := (q+1).factorization 2
  have one : 0<v := Nat.prime_two.factorization_pos_of_dvd pos odd
  have twoPF := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,odd,pos⟩
  have eq := prod_primeFactors_pow_self pos
  rw [←mul_prod_erase _ _ twoPF] at eq
  change 2^v*(∏ p ∈ D, p^(q+1).factorization p)=q+1 at eq
  have simpleProd : (∏ p ∈ D,p^(q+1).factorization p)=∏ p ∈ D,p :=
    prod_congr rfl (fun p hp => by rw [(rule p hp).2,pow_one])
  rw [simpleProd] at eq
  have dpos : 0<∏ p ∈ D,p := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos)
  have vlt : v<M := by
    by_contra! le
    have p1 := Nat.pow_le_pow_right (by decide : 0<2) le
    have p2 := Nat.mul_le_mul_left (2^v) dpos
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_,product_mem F D (fun p hp => (rule p hp).1),List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr vlt,?_⟩,?_⟩⟩
  · apply decide_eq_true
    have l := st.lower q mem
    omega
  · omega

def hits (p : ℕ) (divisors : List ℕ) : Bool :=
  divisors.any (fun d => decide (1<d ∧ d<p ∧ d∣p))

theorem composite_of_hits {p : ℕ} {ds : List ℕ} (h : hits p ds=true) : ¬p.Prime := by
  obtain ⟨d,_,dvd⟩ := List.any_eq_true.mp h
  obtain ⟨one,lt,dvd⟩ := of_decide_eq_true dvd
  intro pr
  rcases (Nat.dvd_prime pr).mp dvd with a|a <;> omega

#print axioms descend
#print axioms enumerated
end UnitaryResearch.SparseTransitions
