import SemiprimeRootPath
/-! The product on the path to the large exceptional base is in one of
two narrow, explicit rational intervals. -/
namespace UnitaryResearch.SemiprimePathBalance
open Nat Finset UnitaryResearch.ComponentModel UnitaryResearch.CofactorSemiprimeClassification
open UnitaryResearch.SemiprimeCoreWidth UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeTwoSmallFactors UnitaryResearch.SemiprimeRootPath
open UnitaryResearch.CofactorWindow (ratio)
open UnitaryResearch.CofactorWindowBound (gain)
set_option maxHeartbeats 1800000

def target (n : ℕ) : ℚ:=if n.factorization 13=1 then 65/64 else 35/32
def contribution (q : ℕ) :=SemiprimePrice.price (q-1)
def edges (Q : List ℕ) :=(Q.map contribution).prod

theorem per {n p q : ℕ} (op : p∈others n) (eq : Half n p=q) :
    ratio (X n p)=contribution q :=by
  have h:=routing (mem_sdiff.mp op).1
  have x : X n p=2*(q-1)+1 :=by omega
  unfold contribution ratio SemiprimePrice.price;rw [x];push_cast;rfl

theorem list_gain {n b : ℕ} (L : List ℕ) (sub : ∀p∈L,p∈others n)
    (ch : (L++[b]).IsChain (fun p q => Half n p=q)) :
    (L.map (fun p => ratio (X n p))).prod=edges (L++[b]).tail :=by
  induction L with
  | nil => rfl
  | cons p L ih =>
    cases L with
    | nil =>
      have eq:=List.rel_of_isChain_cons_cons ch
      simpa [edges] using per (sub p (by simp)) eq
    | cons q Q =>
      have eq:=List.rel_of_isChain_cons_cons ch
      have rest:=ih (fun z hz => sub z (List.mem_cons_of_mem _ hz)) ch.tail
      change ratio (X n p)*(List.map (fun z => ratio (X n z)) (q::Q)).prod=contribution q*edges ((q::Q)++[b]).tail
      rw [per (sub p (by simp)) eq,rest]

theorem balance {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (high : 12≤n.factorization 2) (bm : b∈bad n) (big : 1000<b) :
    ∃L : List ℕ,(L++[b]).Nodup ∧ (L++[b]).toFinset=rest n ∧
      (L++[b]).IsChain (fun p q => Half n p=q) ∧
      (699/700)*target n≤edges (L++[b]).tail ∧ edges (L++[b]).tail<target n :=by
  obtain ⟨sev,e7,e3,e5⟩:=SemiprimeTwoRoots.seven hn two high bm big
  obtain ⟨br,live⟩:=SemiprimeRootPath.live hn two high bm big
  obtain ⟨L,nd,cover,ch⟩:=path (rest n) sdiff_subset b br (fun p hp pb => (live p hp pb).2)
  have inside {p : ℕ} (h : p∈L) : p∈rest n :=cover ▸ List.mem_toFinset.mpr (List.mem_append_left _ h)
  have out : b∉L :=fun h => (List.nodup_append.mp nd).2.2 b h b (by simp) rfl
  have src : L.toFinset=(rest n).erase b :=by
    ext p;simp only [List.mem_toFinset,mem_erase]
    constructor
    · intro h;exact ⟨fun e => out (e ▸ h),inside h⟩
    · rintro ⟨ne,mem⟩
      have vv:=List.mem_toFinset.mp (show p∈(L++[b]).toFinset from cover ▸ mem)
      simpa [ne] using vv
  have lin:=list_gain L (fun _ h => (mem_sdiff.mp (inside h)).1) ch
  have priceEq : gain n ((rest n).erase b)=edges (L++[b]).tail :=by
    rw [←src,gain,List.prod_toFinset _ (List.nodup_append.mp nd).1,lin]
  have exactMem {p : ℕ} (e : n.factorization p=1) : p∈n.primeFactors :=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e];decide
  have so : side n⊆others n :=by
    intro p hp;unfold side at hp
    split at hp
    · rename_i e
      rcases mem_insert.mp hp with rfl|m
      · exact (mem_filter.mp sev).1
      · have v:=mem_singleton.mp m;subst p
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by decide,exactMem e⟩,by decide⟩
    · have v:=mem_singleton.mp hp;subst p;exact (mem_filter.mp sev).1
  have s35 : sm n={3,5} :=by
    ext p;constructor
    · intro h;have hv:=mem_sdiff.mp h;by_contra no;exact hv.2 (mem_sdiff.mpr ⟨hv.1,no⟩)
    · intro h
      have op : p∈O n :=by
        rcases mem_insert.mp h with rfl|h
        · exact mem_erase.mpr ⟨by decide,exactMem e3⟩
        · have v:=mem_singleton.mp h;subst p;exact mem_erase.mpr ⟨by decide,exactMem e5⟩
      exact mem_sdiff.mpr ⟨op,fun ha => (mem_sdiff.mp ha).2 h⟩
  have all : (1+1/(2:ℚ)^n.factorization 2)*gain n (O n)=2 :=by
    simpa only [gain,ratio,O,X,Nat.cast_pow] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  have mop : gain n (sm n)*gain n (others n)=gain n (O n) :=prod_sdiff (f:=fun p => ratio (X n p)) sdiff_subset
  have sep : gain n (rest n)*gain n (side n)=gain n (others n) :=prod_sdiff (f:=fun p => ratio (X n p)) so
  have cut:=mul_prod_erase (rest n) (fun p => ratio (X n p)) br
  change ratio (X n b)*gain n ((rest n).erase b)=gain n (rest n) at cut
  rw [←mop,←sep,←cut,priceEq,s35] at all
  let B : ℚ:=1+1/(2:ℚ)^n.factorization 2
  let G:=edges (L++[b]).tail
  let E:=ratio (X n b)
  have factor : B*E*G=target n :=by
    by_cases h : n.factorization 13=1
    · norm_num [side,h,gain,ratio,X,e3,e5,e7] at all
      norm_num [B,E,G,target,ratio,X,h];nlinarith only [all]
    · norm_num [side,h,gain,ratio,X,e3,e5,e7] at all
      norm_num [B,E,G,target,ratio,X,h];nlinarith only [all]
  have bin : B≤4097/4096 :=by
    have pw:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) high
    have lim:=one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) pw
    dsimp [B];norm_num at lim;rw [one_div];linarith
  have bx:=(info (mem_filter.mp bm).1).2.2
  have ex : E≤1002/1001 :=by
    have :=ranti (by decide : 0<1001) (by omega : 1001≤X n b)
    norm_num [E,ratio] at this ⊢;exact this
  have oneB : 1<B :=by dsimp [B];exact lt_add_of_pos_right _ (by positivity)
  have oneE : 1<E :=by dsimp [E,ratio];exact lt_add_of_pos_right _ (by exact div_pos (by norm_num) (by exact_mod_cast (show 0<X n b by omega)))
  have pos : 0<G :=by dsimp [G,edges];apply List.prod_pos;intro x hx;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hx;unfold contribution SemiprimePrice.price;positivity
  have m:=mul_le_mul bin ex (by linarith) (by norm_num)
  have mm:=mul_le_mul_of_nonneg_right m pos.le
  have one :=one_lt_mul_of_lt_of_le oneB oneE.le
  refine ⟨L,nd,cover,ch,?_,?_⟩
  · change _≤G;rw [←factor];nlinarith only [mm,pos.le]
  · change G<_;rw [←factor];simpa using mul_lt_mul_of_pos_right one pos

#print axioms balance
end UnitaryResearch.SemiprimePathBalance
