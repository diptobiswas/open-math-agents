import ResidualCap
/-! When every binary slot is reserved, all remaining bases are explicitly known. -/
namespace UnitaryResearch.ResidualState
open Finset
set_option maxHeartbeats 1200000

theorem complete_bases {S N D t U b} (st : State S N D t U) (cap : ¬2^(b+1)∣N)
    (L : List (ℕ×ℕ)) (dis : L.Pairwise (fun a c => a.1≠c.1)) (need : targets L D)
    (full : b≤L.length) {q : ℕ} (hq : q∈S) : ∃ x∈L,x.1∣q := by
  by_contra! none
  let R := S.erase q
  have pr : bottom S=q*bottom R := (mul_prod_erase S id hq).symm
  have rem : targets L (bottom R) := by
    intro x hx
    obtain ⟨p,e,d⟩ := need x hx
    have c := (p.coprime_iff_not_dvd.mpr (none x hx)).pow_left x.2
    exact ⟨p,e,c.dvd_of_dvd_mul_left (pr ▸ d.trans (demand st))⟩
  have low r (hr : r∈R) : 1≤r := by have := (st.basic r (mem_of_mem_erase hr)).2.2; omega
  have sz := (reserve R L 1 (by decide) low (fun r hr => (st.basic r (mem_of_mem_erase hr)).2.1)
    (fun _ hr _ hs => st.pairwise _ (mem_of_mem_erase hr) _ (mem_of_mem_erase hs)) dis rem).1
  have rc : R.card+1=S.card := card_erase_add_one hq
  have lim := budget st cap
  omega

def powerList (p h : ℕ) := (List.range (Nat.log 2 h+1)).map (fun k => p^k)

theorem power_mem {q p h : ℕ} (pp : p.Prime) (pow : IsPrimePow q) (d : p∣q) (lt : q<h) :
    q∈powerList p h := by
  obtain ⟨r,k,pr,_,eq⟩ := pow
  have same : p=r := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_iff.mpr pr)).mp (pp.dvd_of_dvd_pow (eq ▸ d))
  have e : p^k=q := same ▸ eq
  apply List.mem_map.mpr
  have le : 2^k≤h := (Nat.pow_le_pow_left pp.two_le k).trans (e ▸ lt.le)
  exact ⟨k,List.mem_range.mpr (by have := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : h≠0)).mpr le; omega),e⟩

def choices (b h t : ℕ) (L : List (ℕ×ℕ)) : List ℕ :=
  if b≤L.length then (L.flatMap (fun x => powerList x.1 h)).filter (fun q => t≤q && q<h)
  else List.range' t (h-t)

theorem choice_mem {S N D t U b h} (st : State S N D t U) (cap : ¬2^(b+1)∣N)
    (L : List (ℕ×ℕ)) (dis : L.Pairwise (fun a c => a.1≠c.1)) (need : targets L D)
    {q : ℕ} (mem : q∈S) (upper : q<h) : q∈choices b h t L := by
  have low := st.floor q mem
  unfold choices
  split
  next yes =>
    obtain ⟨x,hx,div⟩ := complete_bases st cap L dis need yes mem
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨x,hx,power_mem (need x hx).1 (st.basic q mem).2.1 div upper⟩,by simp [low,upper]⟩
  next => exact List.mem_range'.mpr ⟨q-t,by omega,by omega⟩

#print axioms choice_mem
end UnitaryResearch.ResidualState
