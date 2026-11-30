import SemiprimePriceTable

/-! An absolute good-factor gain bound for two exceptions above five. -/
namespace UnitaryResearch.SemiprimeTwoEnvelope
open Nat Finset UnitaryResearch.CofactorSemiprimeProgression UnitaryResearch.SemiprimeCoreWidth
open UnitaryResearch.SemiprimeGoodFibers UnitaryResearch.SemiprimeClassTail
open UnitaryResearch.SemiprimeOneEnvelope (group nonneg)
open UnitaryResearch.SemiprimePriceTable (rate checked shape)
open UnitaryResearch.CofactorWindowBound (gain)
open UnitaryResearch.SemiprimePrice (price)
set_option maxHeartbeats 1900000

def top (n m : ℕ) :=(classes n).filter (fun c => m≤c)
def value (n : ℕ) (T : Finset ℕ) : ℚ :=∏c∈T,group n c

theorem plain {n : ℕ} (U : Finset ℕ) {k : ℕ} {S : ℚ} (ct : U.card≤k)
    (hs : 1≤S) (each : ∀c∈U, group n c≤S) : value n U≤S^k :=by
  have le:=prod_le_prod (fun c _ => nonneg n c) each
  rw [prod_const] at le
  exact le.trans (pow_le_pow_right₀ hs ct)

theorem pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2)
    (m peak : ℕ) (mp : 0 < m) (ml : 3*m ≤ 729) (H S : ℚ) (hs : 1≤S) (sh : S≤H)
    (lim : ∀c, m≤c → c < 3*m → rate c ≤ (if c=peak then H else S)) :
    value n (zone n m)≤H*S :=by
  let U:=zone n m
  have size : U.card≤2 :=(span hn m mp).trans two
  have each c (hc : c∈U) : group n c ≤ (if c=peak then H else S) :=by
    obtain ⟨hit,lo,hi⟩:=mem_filter.mp hc
    exact (checked hn hit (by omega)).trans (lim c lo hi)
  by_cases hit : peak∈U
  · have ct:=card_erase_add_one hit
    have tail:=plain (U.erase peak) (show (U.erase peak).card≤1 by omega) hs
      (fun c hc => by simpa only [if_neg (ne_of_mem_erase hc)] using each c (mem_of_mem_erase hc))
    rw [pow_one] at tail
    have head : group n peak≤H :=by simpa using each peak hit
    change value n U≤_
    unfold value
    rw [←mul_prod_erase U (group n) hit]
    exact mul_le_mul head tail (prod_nonneg (fun c _ => nonneg n c)) (by linarith)
  · have le:=plain U size hs (fun c hc => by
      have ne : c≠peak :=fun eq => hit (eq ▸ hc)
      simpa only [if_neg ne] using each c hc)
    exact le.trans (by rw [pow_two];exact mul_le_mul_of_nonneg_right sh (by linarith))

theorem split (n m : ℕ) : value n (top n m)=value n (zone n m)*value n (top n (3*m)) :=by
  have eq : top n m=zone n m∪top n (3*m) :=by
    ext c;simp only [top,zone,mem_filter,mem_union]
    constructor
    · rintro ⟨h,lo⟩
      by_cases hi : c < 3*m
      · exact Or.inl ⟨h,lo,hi⟩
      · exact Or.inr ⟨h,by omega⟩
    · rintro (⟨h,lo,_⟩|⟨h,lo⟩)
      · exact ⟨h,lo⟩
      · exact ⟨h,by omega⟩
  have ds : Disjoint (zone n m) (top n (3*m)) :=
    Finset.disjoint_left.mpr (fun c h j => (Nat.not_lt_of_ge (mem_filter.mp j).2) (mem_filter.mp h).2.2)
  rw [eq,value,prod_union ds];rfl

theorem envelope {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : (bad n).card≤2) :
    gain n (good n)≤593/500 :=by
  have a:=pair hn two 3 3 (by decide) (by decide) (1083208/1000000) 1 (by norm_num) (by norm_num)
    (by intro c lo hi;unfold rate;split_ifs <;> first | omega | norm_num)
  have b:=pair hn two 9 9 (by decide) (by decide) (1042225/1000000) (1024927/1000000) (by norm_num) (by norm_num)
    (by intro c lo hi;unfold rate;split_ifs <;> first | omega | norm_num)
  have c:=pair hn two 27 39 (by decide) (by decide) (1009636/1000000) (1003639/1000000) (by norm_num) (by norm_num)
    (by intro c lo hi;unfold rate;split_ifs <;> first | omega | norm_num)
  have d:=pair hn two 81 105 (by decide) (by decide) (1003624/1000000) (1002697/1000000) (by norm_num) (by norm_num)
    (by intro c lo hi;unfold rate;split_ifs <;> first | omega | norm_num)
  have e:=pair hn two 243 249 (by decide) (by decide) (1001545/1000000) (1001220/1000000) (by norm_num) (by norm_num)
    (by intro c lo hi;unfold rate;split_ifs <;> first | omega | norm_num)
  have f:=price_tail hn (top n 729) (filter_subset ..) 729 (by decide)
    (fun _ hc => (mem_filter.mp hc).2) 2 two (by decide)
  have eq : top n 3=classes n :=by
    apply filter_eq_self.mpr;intro c hc;have :=shape hn hc;omega
  have all : value n (top n 3)=∏u∈sent n,price u :=by
    rw [eq,value]
    exact Finset.prod_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem oddPart hu) price
  rw [translate hn,←all,split n 3,split n 9,split n 27,split n 81,split n 243]
  have vn T : 0≤value n T :=prod_nonneg (fun c _ => nonneg n c)
  change value n (top n 729)≤_ at f
  have ef:=mul_le_mul e f (vn _) (by norm_num)
  have def':=mul_le_mul d ef (mul_nonneg (vn _) (vn _)) (by norm_num)
  have cdef:=mul_le_mul c def' (mul_nonneg (vn _) (mul_nonneg (vn _) (vn _))) (by norm_num)
  have bcdef:=mul_le_mul b cdef (mul_nonneg (vn _) (mul_nonneg (vn _) (mul_nonneg (vn _) (vn _)))) (by norm_num)
  have res:=mul_le_mul a bcdef (mul_nonneg (vn _) (mul_nonneg (vn _) (mul_nonneg (vn _) (mul_nonneg (vn _) (vn _))))) (by norm_num)
  exact res.trans (by norm_num)
#print axioms envelope
end UnitaryResearch.SemiprimeTwoEnvelope
