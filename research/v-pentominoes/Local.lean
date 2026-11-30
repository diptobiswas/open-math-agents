import Mathlib

/-! A 9 by 9 corner of the nonnegative quadrant forces at least two uncovered
cells. The certificate can suggest cells to branch on. Its verifier enumerates
every admissible covering piece independently of these suggestions. -/
namespace VPentominoCorner

/-- Cells are encoded at stride 11, to retain the two-cell overhang. -/
def cellBit (p : ℕ) : ℕ := 11 * (p / 9) + p % 9

/-- Indices below 324 denote V placements. The remaining indices 324..404
denote one-cell holes. The row and column masks are translates in the box. -/
def shape (i : ℕ) : ℕ :=
  if i < 324 then
    let o := i % 4
    let rowMask := 7 <<< (22 * (o / 2))
    let colMask := (1 + 2^11 + 2^22) <<< (2 * (o % 2))
    (rowMask ||| colMask) <<< cellBit (i / 4)
  else 1 <<< cellBit (i-324)

def options (p : ℕ) : List ℕ :=
  (List.range 405).filter fun i => (shape i).testBit (cellBit p)

def clash (i j : ℕ) : Bool :=
  i != j && ((shape i &&& shape j != 0) || (i ≥ 324 && j ≥ 324))

/-- Selecting all placements and the uncovered singletons of a corner gives
these conditions if at most one cell is uncovered. -/
structure OneHoleCover (sel : ℕ → Prop) : Prop where
  cover : ∀ p < 81, ∃ i ∈ options p, sel i
  compatible : ∀ i j, sel i → sel j → clash i j = false

private def tree : Array (ℕ × List (ℕ × ℕ)) := #[(0,[(0, 1),(1, 122),(2, 162),(324, 199)]),(10,[(40, 2),(41, 70),(42, 83),(334, 92)]),(3,[(13, 3),(327, 47)]),(27,[(110, 4),(351, 15)]),(13,[(47, 5),(54, 7),(337, 11)]),(20,[(344, 6)]),(21,[]),(20,[(82, 8),(344, 10)]),(21,[(345, 9)]),(30,[]),(29,[]),(37,[(79, 12),(149, 13)]),(20,[]),(20,[(81, 14)]),(29,[]),(13,[(47, 16),(54, 17)]),(20,[]),(20,[(75, 18),(82, 46)]),(21,[(86, 19)]),(6,[(24, 20),(25, 43),(26, 44)]),(16,[(64, 21),(65, 39),(66, 41)]),(45,[(180, 22),(181, 35),(182, 37)]),(55,[(220, 23),(221, 29),(222, 33)]),(48,[(193, 24)]),(72,[(290, 25)]),(58,[(227, 26),(234, 27)]),(65,[]),(65,[(262, 28)]),(66,[]),(48,[(193, 30)]),(58,[(234, 31)]),(64,[(258, 32)]),(65,[]),(56,[(225, 34)]),(65,[]),(54,[(218, 36)]),(55,[]),(46,[(185, 38)]),(55,[]),(25,[(102, 40)]),(26,[]),(17,[(69, 42)]),(26,[]),(15,[]),(7,[(29, 45)]),(16,[]),(21,[]),(27,[(110, 48)]),(37,[(79, 49),(149, 50)]),(20,[]),(20,[(11, 51),(81, 69)]),(29,[(117, 52)]),(5,[(20, 53),(21, 65),(22, 67)]),(15,[(60, 54),(61, 60),(62, 63)]),(8,[(33, 55)]),(32,[(130, 56)]),(42,[(99, 57),(169, 58)]),(25,[]),(25,[(101, 59)]),(34,[]),(8,[(33, 61)]),(24,[(98, 62)]),(25,[]),(16,[(65, 64)]),(25,[]),(14,[(58, 66)]),(15,[]),(6,[(25, 68)]),(15,[]),(29,[]),(3,[(13, 71),(327, 81)]),(13,[(54, 72),(337, 79)]),(19,[(78, 73),(343, 75)]),(20,[(344, 74)]),(29,[]),(20,[(75, 76),(82, 77)]),(27,[]),(27,[(110, 78)]),(28,[]),(19,[(78, 80)]),(20,[]),(19,[(78, 82)]),(20,[]),(11,[(45, 84),(335, 86)]),(20,[(344, 85)]),(21,[]),(27,[(110, 87)]),(37,[(149, 88)]),(20,[(11, 89),(81, 90)]),(3,[]),(3,[(13, 91)]),(12,[]),(3,[(7, 93),(12, 94),(13, 98),(14, 120)]),(11,[]),(19,[(78, 95)]),(11,[(46, 96)]),(13,[(53, 97)]),(22,[]),(6,[(24, 99),(25, 114),(26, 118)]),(19,[(76, 100),(77, 103),(78, 110)]),(11,[(45, 101)]),(27,[(110, 102)]),(29,[]),(11,[(45, 104)]),(27,[(108, 105),(109, 107),(110, 109)]),(37,[(150, 106)]),(38,[]),(36,[(146, 108)]),(37,[]),(28,[]),(27,[(110, 111)]),(21,[(50, 112),(81, 113)]),(11,[]),(11,[]),(15,[(55, 115),(62, 117)]),(13,[(44, 116)]),(22,[]),(16,[]),(7,[(29, 119)]),(16,[]),(4,[(17, 121)]),(13,[]),(9,[(38, 123),(333, 125)]),(10,[(334, 124)]),(19,[]),(10,[(42, 126)]),(18,[(74, 127)]),(3,[(12, 128),(13, 159),(14, 160)]),(13,[(52, 129),(53, 153),(54, 157)]),(6,[(25, 130)]),(16,[(59, 131),(66, 132)]),(23,[]),(23,[(87, 133),(94, 152)]),(24,[(98, 134)]),(45,[(180, 135),(181, 148),(182, 150)]),(55,[(220, 136),(221, 142),(222, 146)]),(48,[(193, 137)]),(72,[(290, 138)]),(58,[(227, 139),(234, 140)]),(65,[]),(65,[(262, 141)]),(66,[]),(48,[(193, 143)]),(58,[(234, 144)]),(64,[(258, 145)]),(65,[]),(56,[(225, 147)]),(65,[]),(54,[(218, 149)]),(55,[]),(46,[(185, 151)]),(55,[]),(24,[]),(6,[(25, 154)]),(16,[(66, 155)]),(22,[(90, 156)]),(23,[]),(14,[(57, 158)]),(23,[]),(12,[]),(4,[(17, 161)]),(13,[]),(1,[(5, 163),(325, 165)]),(10,[(334, 164)]),(11,[]),(2,[(9, 166)]),(10,[(41, 167)]),(5,[(20, 168),(21, 195),(22, 197)]),(27,[(108, 169),(109, 192),(110, 194)]),(37,[(148, 170),(149, 188),(150, 190)]),(54,[(218, 171)]),(64,[(187, 172),(257, 173)]),(47,[]),(47,[(119, 174),(189, 187)]),(56,[(225, 175)]),(15,[(60, 176),(61, 182),(62, 185)]),(8,[(33, 177)]),(32,[(130, 178)]),(42,[(99, 179),(169, 180)]),(25,[]),(25,[(101, 181)]),(34,[]),(8,[(33, 183)]),(24,[(98, 184)]),(25,[]),(16,[(65, 186)]),(25,[]),(56,[]),(46,[(186, 189)]),(47,[]),(38,[(153, 191)]),(47,[]),(36,[(146, 193)]),(37,[]),(28,[]),(14,[(58, 196)]),(15,[]),(6,[(25, 198)]),(15,[]),(1,[(4, 200),(5, 203),(6, 216)]),(9,[(38, 201)]),(11,[(45, 202)]),(20,[]),(4,[(16, 204),(17, 210),(18, 214)]),(9,[(36, 205),(37, 207),(38, 209)]),(19,[(78, 206)]),(20,[]),(18,[(74, 208)]),(19,[]),(10,[]),(13,[(47, 211),(54, 213)]),(9,[(36, 212)]),(20,[]),(14,[]),(5,[(21, 215)]),(14,[]),(2,[(9, 217)]),(11,[])]

private def stepTo (edges : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (edges.lookup i).getD tree.size

private def refuted : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, node, path =>
    let (p,edges) := tree[node]?.getD (81,[])
    decide (p < 81) && (options p).all fun i =>
      path.any (clash i) || refuted fuel (stepTo edges i) (i::path)

private theorem sound (sel : ℕ → Prop) (ok : OneHoleCover sel)
    (fuel node : ℕ) (path : List ℕ) (hp : ∀ j ∈ path, sel j) :
    refuted fuel node path = false := by
  induction fuel generalizing node path with
  | zero => rfl
  | succ fuel ih =>
    unfold refuted
    generalize tree[node]?.getD (81,[]) = t
    rcases t with ⟨p,edges⟩
    by_cases h : p < 81
    · obtain ⟨i,hi,hs⟩ := ok.cover p h
      have hpath : path.any (clash i) = false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        obtain ⟨j,hj,hbad⟩ := List.any_eq_true.mp bad
        simp [ok.compatible i j hs (hp j hj)] at hbad
      have hh := ih (stepTo edges i) (i::path) (by simpa [hs] using hp)
      simp only [h, decide_true, Bool.true_and, Bool.eq_false_iff]
      intro hall
      have hchosen := List.all_eq_true.mp hall i hi
      simp [hpath,hh] at hchosen
    · simp [h]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem checked : refuted 42 0 [] = true := by decide +kernel

/-- No choice of the 324 corner placements and at most one singleton covers
all 81 cells without tile overlap (including in the overhang). -/
theorem nine_by_nine_needs_two (sel : ℕ → Prop) : ¬ OneHoleCover sel := by
  intro h
  have := sound sel h 42 0 [] (by simp)
  simp [checked] at this

end VPentominoCorner
#print axioms VPentominoCorner.nine_by_nine_needs_two
