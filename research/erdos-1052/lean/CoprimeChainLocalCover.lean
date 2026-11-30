import CoprimeChainEndpointProduct
import CoprimeChainLocalSearch
import CofactorChainFiniteness
/-! Finiteness for ordinary divisibility blocks when each fixed odd prime
has bounded valuation. There is no common bound on the valuations. -/
namespace UnitaryResearch.CoprimeChainLocalCover
open Nat Finset UnitaryResearch.CoprimeChainLocalSearch
open UnitaryResearch.CoprimeChainLocalOrbit (Limits)
open UnitaryResearch.CoprimeChainEndpointProduct (cost costs ends Divides)
open UnitaryResearch.CoprimeChainSearch (State top Allowed forward restart)
open UnitaryResearch.CoprimeChainCover (Ready Fits raised allowedWith forward_tail restart_tail)
set_option maxHeartbeats 2200000
def Edge (x y : ℕ) :=∃m : ℕ,2   ≤   m ∧ y+1=m*x
theorem grows (x y : ℕ) (e : Edge x y) : 2*(x-1)   ≤   y-1 :=by
  obtain ⟨m,lo,eq⟩:=e;have :=Nat.mul_le_mul_right x lo;omega
private theorem rpos (L : List ℕ) : 0<raised L :=by
  induction L with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (by omega : 0<1+x) ih
theorem inherited {f : ℕ→ℕ} {C v : ℕ} (cp : 0<C) (vp : 0<v) (cap : Limits f C)
    (dv : v∣C) : Limits f v :=by
  have le:=(Nat.factorization_le_iff_dvd vp.ne' cp.ne').mpr dv
  exact fun p pp pn => (le p).trans (cap p pp pn)
theorem walk {f : ℕ→ℕ} {C : ℕ} (cp : 0<C) (cap : Limits f C) (s : State)
    (A : List ℕ) (B : List (List ℕ)) (r : Ready s (A++B.flatten)) (a : (s.x::A).IsChain Edge)
    (c : ∀L∈B,L.IsChain Edge) (ct : B.length   ≤   s.slots) (control : s.v*(cost s.x A*costs B)∣C) :
    ∃t,Reach f s t ∧ t.used=s.used*(A++B.flatten).prod :=by
  cases A with
  | cons y ys =>
    have h:=List.isChain_cons_cons.mp a
    obtain ⟨m,lo,hy⟩:=h.1
    have one:=allowedWith grows r ((y::ys)::B) rfl (fun L mem => by
      rcases List.mem_cons.mp mem with rfl|mem;exact h.2;exact c L mem)
      (by simpa using Nat.add_le_add_right ct 1)
    let t:=forward s y
    have lower : 0 < m :=by omega
    have next:=forward_tail r one lower hy
    have dv : t.v*(cost t.x ys*costs B)∣C :=by
      change s.v*((((y+1)/s.x)*cost y ys)*costs B)∣C at control
      change (((y+1)/s.x)*s.v)*(cost y ys*costs B)∣C
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using control
    have st : Next f s t :=Next.follow one r.xp r.vp lo hy (inherited cp next.vp cap ((dvd_mul_right ..).trans dv))
    obtain ⟨u,reach,prod⟩:=walk cp cap t ys B next h.2 c ct dv
    refine ⟨u,Reach.more st reach,?_⟩
    change u.used=s.used*(y*(ys++B.flatten).prod);rw [prod,(move f st).2.1];exact Nat.mul_assoc ..
  | nil =>
    cases B with
    | nil => exact ⟨s,Reach.here _,by simp⟩
    | cons J Js =>
      have cc (L) (h : L∈Js) :=c L (List.mem_cons_of_mem _ h)
      have lp : 0<s.slots :=by simp only [List.length_cons] at ct;omega
      have ct' : Js.length    ≤    s.slots-1 :=by simp only [List.length_cons] at ct;omega
      cases J with
      | nil => exact walk cp cap s [] Js r a cc (by omega) (by simpa [cost,costs] using control)
      | cons y ys =>
        have one:=allowedWith grows r ((y::ys)::Js) rfl c (ct.trans (by omega))
        let t:=restart s y
        have next:=restart_tail r one
        have dv : t.v*(cost t.x ys*costs Js)∣C :=by
          change s.v*(1*((((y+1)/1)*cost y ys)*costs Js))∣C at control
          change ((y+1)*s.v)*(cost y ys*costs Js)∣C
          simpa only [Nat.div_one,one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using control
        have st : Next f s t :=Next.start one r.vp lp (inherited cp next.vp cap ((dvd_mul_right ..).trans dv))
        obtain ⟨u,reach,prod⟩:=walk cp cap t ys Js next (c (y::ys) (by simp)) cc ct' dv
        refine ⟨u,Reach.more st reach,?_⟩
        change u.used=s.used*(y*(ys++Js.flatten).prod);rw [prod,(move f st).2.1];exact Nat.mul_assoc ..
termination_by A.length+B.flatten.length+B.length
decreasing_by all_goals subst_vars; simp <;> omega
def Represented (N D k z : ℕ) :=∃B : List (List ℕ),
  B.length   ≤   k ∧ (∀L∈B,L.IsChain Edge) ∧ (∀x∈B.flatten,2   ≤   x) ∧
  B.flatten.Pairwise (·   ≤   ·) ∧ B.flatten.Pairwise Nat.Coprime ∧
  N*B.flatten.prod=D*raised B.flatten ∧ z=B.flatten.prod
def EndpointRepresentation (N D k z : ℕ) (f : ℕ→ℕ) :=∃B : List (List ℕ),
  B.length  ≤  k ∧ (∀L∈B,L.IsChain Edge) ∧ (∀x∈B.flatten,2  ≤  x) ∧
  B.flatten.Pairwise (·  ≤  ·) ∧ B.flatten.Pairwise Nat.Coprime ∧
  N*B.flatten.prod=D*raised B.flatten ∧ z=B.flatten.prod ∧ Limits f (N*ends B)
theorem reaches {N D k z : ℕ} {f : ℕ→ℕ} (dp : 0<D) (h : EndpointRepresentation N D k z f) :
    ∃t,Reach f ⟨N,D,1,k,1⟩ t ∧ t.used=z :=by
  let s : State:=⟨N,D,1,k,1⟩
  obtain ⟨B,ct,ch,fl,so,cp,eq,rfl,cap⟩:=h
  have r : Ready s ([]++B.flatten) :=⟨by simpa only [Fits,top,s,mul_one,List.nil_append] using eq,dp,Nat.zero_lt_one,fl,so,cp,by simp [s]⟩
  have pos : 0<N*B.flatten.prod :=eq ▸ Nat.mul_pos dp (rpos _)
  have pp:=Nat.pos_of_mul_pos_left pos
  have mul:=CoprimeChainEndpointProduct.total B (fun L hl => List.IsChain.imp (fun x y h => by
    obtain ⟨m,_,hy⟩:=h
    exact show Divides x y from ⟨m,hy.trans (Nat.mul_comm ..)⟩) (ch L hl))
  have eqn : N*ends B=D*costs B :=by
    apply Nat.eq_of_mul_eq_mul_right pp
    calc N*ends B*B.flatten.prod=(N*B.flatten.prod)*ends B :=by ring
         _=D*(raised B.flatten*ends B) :=by rw [eq];ring
         _=_ :=by rw [←mul];ring
  have ep : 0<N*ends B :=by
    have divisor:=CoprimeChainEndpointProduct.divides B
    have posE:=Nat.pos_of_dvd_of_pos divisor pp
    exact Nat.mul_pos (Nat.pos_of_mul_pos_right pos) posE
  obtain ⟨u,re,vu⟩:=walk ep cap s [] B r (by simp) ch ct (by change D*(1*costs B)∣N*ends B;rw [eqn,one_mul])
  exact ⟨u,re,by simpa [s] using vu⟩
theorem endpointFinite {N D : ℕ} (dp : 0<D) (f : ℕ→ℕ) (k : ℕ) :
    {z | EndpointRepresentation N D k z f}.Finite :=by
  let s : State:=⟨N,D,1,k,1⟩
  apply ((CoprimeChainLocalSearch.finite f s).image State.used).subset
  exact fun _ h => reaches dp h
theorem finite {N D : ℕ} (dp : 0<D) (f : ℕ→ℕ) (k : ℕ) :
    {z | Represented N D k z ∧ Limits f (N*z)}.Finite :=by
  apply (endpointFinite (N:=N) dp f k).subset
  rintro z ⟨⟨B,ct,ch,fl,so,cp,eq,rfl⟩,cap⟩
  have pos : 0<N*B.flatten.prod :=eq ▸ Nat.mul_pos dp (rpos _)
  have sub:=Nat.mul_dvd_mul_left N (CoprimeChainEndpointProduct.divides B)
  exact ⟨B,ct,ch,fl,so,cp,eq,rfl,inherited pos (Nat.pos_of_dvd_of_pos sub pos) cap sub⟩
open UnitaryResearch.CofactorChainFiniteness (ordered pmem exacts)
open UnitaryResearch.ComponentModel (X)
def Covered (n k : ℕ) :=∃B : List (List ℕ), B.length   ≤   k ∧ B.flatten=ordered n ∧ ∀L∈B,L.IsChain Edge
theorem facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∀x∈ordered n,2 ≤ x) ∧ (ordered n).Pairwise (· ≤ ·) ∧ (ordered n).Pairwise Nat.Coprime ∧
    2*(ordered n).prod=1*raised (ordered n) ∧ n=(ordered n).prod :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz;obtain ⟨p,pm,rfl⟩:=pmem hz
    exact (Nat.prime_of_mem_primeFactors pm).two_le.trans (Nat.le_self_pow (by have :=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos pm;omega : n.factorization p≠0) p)
  · exact pairwise_sort ..
  · apply (sort_nodup ..).pairwise_of_forall_ne
    intro x hx y hy ne
    obtain ⟨p,pm,rfl⟩:=pmem hx
    obtain ⟨q,qm,rfl⟩:=pmem hy
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)).mpr (fun e => ne (e ▸ rfl))).pow _ _
  · have prod : (ordered n).prod=n :=by
      have m (L : List ℕ) : L.map (fun x => x)=L :=by induction L <;> simp_all
      simpa only [m] using (exacts n (fun x => x)).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    rw [prod,one_mul,raised,exacts];exact (UnitaryResearch.unitary_product hn).symm
  · have m (L : List ℕ) : L.map (fun x => x)=L :=by induction L <;> simp_all
    simpa only [m] using (Nat.prod_primeFactors_pow_factorization hn.2.ne').trans (exacts n (fun x => x)).symm
def EndpointCover (n k : ℕ) (f : ℕ→ℕ) :=∃B : List (List ℕ), B.length ≤ k ∧
    B.flatten=ordered n ∧ (∀L∈B,L.IsChain Edge) ∧ Limits f (ends B)
theorem endpointUnitary (f : ℕ→ℕ) (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ EndpointCover n k f}.Finite :=by
  apply (endpointFinite (N:=2) (D:=1) (by decide) f k).subset
  rintro n ⟨hn,B,ct,eq,ch,cap⟩
  obtain ⟨fl,so,cp,prod,val⟩:=facts hn
  refine ⟨B,ct,ch,eq ▸ fl,eq ▸ so,eq ▸ cp,eq ▸ prod,eq ▸ val,?_⟩
  have pp : 0<(ordered n).prod :=val ▸ hn.2
  have ed:=CoprimeChainEndpointProduct.divides B
  have pos:=Nat.pos_of_dvd_of_pos ed (eq ▸ pp)
  intro p pr pn
  rw [Nat.factorization_mul (by decide) pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (fun dv => pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)),zero_add]
  exact cap p pr pn
theorem unitary (f : ℕ→ℕ) (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Covered n k ∧ Limits f n}.Finite :=by
  apply (endpointUnitary f k).subset
  rintro n ⟨hn,⟨B,ct,eq,ch⟩,cap⟩
  have sd:=CoprimeChainEndpointProduct.divides B
  have d : ends B∣n :=by rwa [eq,←(facts hn).2.2.2.2] at sd
  exact ⟨hn,B,ct,eq,ch,inherited hn.2 (Nat.pos_of_dvd_of_pos d hn.2) cap d⟩
theorem assigned_iff :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 ↔
    ∃k,∃f : ℕ→ℕ,∀n,Erdos1052.IsUnitaryPerfect n → EndpointCover n k f :=by
  rw [Equivalence.assigned_iff_finite]
  constructor
  · intro all
    obtain ⟨T,hT⟩:=all.exists_finset
    refine ⟨T.sup (fun n => (ordered n).length),fun p => T.sup (fun n => n.factorization p),?_⟩
    intro n hn
    let B:=(ordered n).map (fun x => [x])
    have inT:=(hT n).mpr hn
    have split (L : List ℕ) : (L.map (fun x => [x])).flatten=L :=by
      induction L with
      | nil => rfl
      | cons x xs ih => change x::(xs.map (fun z => [z])).flatten=x::xs;rw [ih]
    have eq : B.flatten=ordered n :=split _
    have el (L : List ℕ) : ends (L.map fun x => [x])=L.prod :=by
      induction L with
      | nil => rfl
      | cons x xs ih => change x*ends (xs.map fun z => [z])=x*xs.prod;rw [ih]
    refine ⟨B,by simpa [B] using Finset.le_sup (f:=fun n => (ordered n).length) inT,eq,?_,?_⟩
    · intro L hl;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hl;simp
    · intro p _ _
      rw [show ends B=n from (el _).trans (facts hn).2.2.2.2.symm]
      exact Finset.le_sup (f:=fun n => n.factorization p) inT
  · rintro ⟨k,f,h⟩;exact (endpointUnitary f k).subset (fun n hn => ⟨hn,h n hn⟩)
theorem escape {S : Set ℕ} (inf : S.Infinite) (k : ℕ) (B : ℕ→List (List ℕ))
    (valid : ∀n∈S,Erdos1052.IsUnitaryPerfect n ∧ (B n).length ≤ k ∧ (B n).flatten=ordered n ∧
      ∀L∈B n,L.IsChain Edge) :
    ∃p,p.Prime ∧ p≠2 ∧ ∀e,∃n∈S,e<(ends (B n)).factorization p :=by
  classical
  by_contra! bound
  let f (p : ℕ):=if h : p.Prime ∧ p≠2 then Classical.choose (bound p h.1 h.2) else 0
  apply inf
  apply (endpointUnitary f k).subset
  intro n hn
  obtain ⟨up,ct,eq,ch⟩:=valid n hn
  refine ⟨up,B n,ct,eq,ch,?_⟩
  intro p pp pn
  have both:=And.intro pp pn
  simpa only [f,dif_pos both] using Classical.choose_spec (bound p pp pn) n hn
#print axioms assigned_iff
#print axioms escape
#print axioms endpointUnitary
#print axioms endpointFinite
#print axioms finite
#print axioms unitary
end UnitaryResearch.CoprimeChainLocalCover
