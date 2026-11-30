import ExchangeHeight

/-! The five-step bound is uniform in the starting number, even if that
number is an undiscovered unitary perfect number. -/
namespace UnitaryResearch.FiniteExchange
open UnitaryResearch.OneComponent UnitaryResearch.ExchangeClosure UnitaryResearch.ExchangeHeight

inductive Chain : ℕ → ℕ → ℕ → Prop
  | empty (n : ℕ) : Chain n n 0
  | step {n w v k : ℕ} (move : Move n w) (old : Erdos1052.IsUnitaryPerfect n)
      (next : Erdos1052.IsUnitaryPerfect w) (tail : Chain w v k) : Chain n v (k+1)

theorem chain_bound {n v k : ℕ} (h : Chain n v k) : k+rank v≤rank n := by
  induction h with
  | empty n => simp
  | step move hn hw _ ih => have := decreases move hn hw; omega

theorem at_most_five {n v k : ℕ} (h : Chain n v k) : k≤5 := by
  have := chain_bound h
  have := rank_le_five n
  omega

def cover (n : ℕ) : ℕ → List ℕ
  | 0 => [n]
  | k+1 => n::(options n).flatMap (fun w => cover w k)

private theorem mem_cover {n v k : ℕ} (h : Chain n v k) (j : ℕ) (le : k≤j) : v∈cover n j := by
  induction h generalizing j with
  | empty n => cases j <;> simp [cover]
  | @step n w v k move hn hw tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨w,in_options move hn hw,ih j (by omega)⟩

private theorem lengths {α β : Type} (xs : List α) (f : α→List β) (t : ℕ)
    (bound : ∀ x, (f x).length≤t) : (xs.flatMap f).length≤xs.length*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have := bound x
    omega

private theorem three_options (n : ℕ) : (options n).length≤3 := by
  have bound (x) : (candidate n x).length≤1 := by simp only [candidate]; split <;> simp
  exact (lengths pairs (candidate n) 1 bound).trans (by decide)

def treeSize : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+3*treeSize k

private theorem length_cover (k n : ℕ) : (cover n k).length≤treeSize k := by
  induction k generalizing n with
  | zero => simp [cover,treeSize]
  | succ k ih =>
    have le := lengths (options n) (fun w => cover w k) (treeSize k) ih
    have more := Nat.mul_le_mul_right (treeSize k) (three_options n)
    simp only [cover,List.length_cons,treeSize]
    omega

theorem finite_from (n : ℕ) :
    ∃ S : Finset ℕ, S.card≤364 ∧ ∀ v k, Chain n v k → v∈S := by
  refine ⟨(cover n 5).toFinset,?_,?_⟩
  · exact (List.toFinset_card_le _).trans ((length_cover 5 n).trans (by decide))
  · intro v k h
    exact List.mem_toFinset.mpr (mem_cover h 5 (at_most_five h))

theorem six_to_sixty : Nonempty (Move 6 60) :=
  ⟨⟨2,5,1,1,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩⟩

theorem six_to_ninety : Nonempty (Move 6 90) :=
  ⟨⟨3,5,1,1,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩⟩

#print axioms at_most_five
#print axioms finite_from
end UnitaryResearch.FiniteExchange
