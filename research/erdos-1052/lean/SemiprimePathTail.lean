import SemiprimePathBalance
import SemiprimePrimeTail
/-! Bounds for any remaining list of distinct prime-shift recipients. -/
namespace UnitaryResearch.SemiprimePathTail
open Nat Finset UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimePrice UnitaryResearch.SemiprimeGoodFibers
open UnitaryResearch.SemiprimeOneEnvelope (group)
open UnitaryResearch.SemiprimePathBalance (edges contribution)
set_option maxHeartbeats 1800000

structure Recipients (n : ℕ) (Q : List ℕ) : Prop where
  nodup : Q.Nodup
  seen : ∀q∈Q,q-1∈sent n
  large : ∀q∈Q,5<q

def keys (Q : List ℕ) :=Q.toFinset.image (fun q => q-1)
theorem subset {n Q} (h : Recipients n Q) : keys Q⊆sent n :=by
  intro u hu;obtain ⟨q,hq,rfl⟩:=mem_image.mp hu;exact h.seen q (List.mem_toFinset.mp hq)
theorem inj {n Q} (h : Recipients n Q) : Set.InjOn (fun q : ℕ => q-1) (Q.toFinset:Set ℕ) :=by
  intro p hp q hq eq;change p-1=q-1 at eq;have :=h.large p (List.mem_toFinset.mp hp);have :=h.large q (List.mem_toFinset.mp hq);omega
theorem prices {n Q} (h : Recipients n Q) : (∏u∈keys Q,price u)=edges Q :=by
  rw [keys,prod_image (inj h),List.prod_toFinset _ h.nodup];rfl

theorem core_tail {n Q} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (h : Recipients n Q) (m : ℕ) (mp : 6<4*m) (low : ∀q∈Q,m≤core q) :
    edges Q≤4*(m:ℚ)/(4*(m:ℚ)-6) :=by
  let U:=keys Q
  let T:=U.image oddPart
  let v (c : ℕ) :=∏u∈U with oddPart u=c,price u
  have grouped : (∏c∈T,v c)=∏u∈U,price u :=
    Finset.prod_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem oddPart hu) price
  have sub : T⊆classes n :=image_subset_image (f:=oddPart) (subset h)
  have floor c (hc : c∈T) : m≤c :=by
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hc
    obtain ⟨q,qm,rfl⟩:=mem_image.mp hu
    exact low q (List.mem_toFinset.mp qm)
  have pt c (_ : c∈T) : v c≤group n c :=by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro u hu;exact mem_filter.mpr ⟨subset h (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    · intro u _;dsimp [price];positivity
    · intro u _ _;unfold price;exact le_add_of_nonneg_right (by positivity)
  have guard:=SemiprimeClassTail.price_tail hn T sub m (by omega) floor 2 two (by omega)
  have upper:=prod_le_prod (f:=v) (g:=group n) (fun c _ => prod_nonneg (fun u _ => by dsimp [price];positivity)) pt
  rw [grouped,prices h] at upper
  exact upper.trans (by norm_num at guard ⊢;exact guard)

theorem floor_mass {n Q} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (h : Recipients n Q) (t : ℕ) (low : ∀q∈Q,2^t≤q-1) :
    (1-(2*(t:ℚ)+4)/(2:ℚ)^t)*edges Q≤1 :=by
  let V:=Q.toFinset
  let U:=keys Q
  have le : V⊆(region n 0).filter (fun q => 2^t≤q-1) :=by
    intro q hq;have qm:=List.mem_toFinset.mp hq
    have d:=data hn (h.seen q qm)
    have eq : q-1+1=q :=by have :=h.large q qm;omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨eq ▸ d.2.2.2.1,Nat.zero_le _⟩,low q qm⟩
  have tot:=SemiprimePrimeTail.tail hn t
  have valid q (hq : q∈(region n 0).filter (fun q => 2^t≤q-1)) (_ : q∉V) : 0≤SemiprimePrimeTail.weight q :=by
    have m:=(mem_filter.mp hq).2
    have z:=Nat.one_le_pow t 2 (by decide)
    have non : (0:ℚ)≤(q:ℚ)-1 :=by exact_mod_cast (by omega : (0:ℤ)≤q-1)
    unfold SemiprimePrimeTail.weight;positivity
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg le valid
  have sumEq : 2*(∑u∈U,budget u)=∑q∈V,SemiprimePrimeTail.weight q :=by
    change 2*(∑u∈keys Q,budget u)=_
    rw [keys,sum_image (inj h),mul_sum]
    apply sum_congr rfl;intro q hq
    have qp:=h.large q (List.mem_toFinset.mp hq)
    unfold budget SemiprimePrimeTail.weight
    rw [Nat.cast_sub (by omega : 1≤q)];push_cast;rw [one_div,mul_inv_rev];ring
  have kk : ((bad n).card:ℚ)≤2 :=by exact_mod_cast two
  have ub : ((bad n).card:ℚ)*(2*t+4)/(2:ℚ)^t≤2*(2*t+4)/(2:ℚ)^t :=by gcongr
  have sumCap : (∑u∈U,budget u)≤(2*(t:ℚ)+4)/(2:ℚ)^t :=by
    have hh:=sumEq.le.trans (sub.trans (tot.trans ub));rw [mul_div_assoc] at hh;linarith only [hh]
  let P:=∏u∈U,(1+budget u)
  have pn : 0≤P :=prod_nonneg (fun u _ => by unfold budget;positivity)
  have bound:=product U
  change (1-∑u∈U,budget u)*P≤1 at bound
  have priceBound : edges Q≤P :=by
    rw [←prices h]
    apply prod_le_prod (fun u _ => by unfold price;positivity)
    intro u hu;have d:=data hn (subset h hu)
    have up : 0<u :=by have :=d.2.2.2.2.1.two_le;omega
    unfold price budget
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases pos : 0≤1-(2*(t:ℚ)+4)/(2:ℚ)^t
  · apply (mul_le_mul_of_nonneg_left priceBound pos).trans
    nlinarith only [mul_le_mul_of_nonneg_right sumCap pn,bound]
  · have en : 0≤edges Q :=by rw [←prices h];exact prod_nonneg (fun u _ => by unfold price;positivity)
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) en).trans (by norm_num)
#print axioms floor_mass
#print axioms core_tail
end UnitaryResearch.SemiprimePathTail
