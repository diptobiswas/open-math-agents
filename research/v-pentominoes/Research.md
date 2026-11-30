# Exactly two holes suffice in a quadrant packed with V-pentominoes

There is a packing of the nonnegative integer quadrant by V-pentominoes whose only uncovered cells are (0,0) and (0,2). Conversely, every packing leaves at least two holes in the first 9 × 9 corner alone. The optimal number of holes in the quadrant is therefore exactly two.

This settles the corner question that arose in work on Rahid Zaman’s square-board conjecture. No isolated corner of any fixed size can force three holes. For a finite corner of side k, keep every tile of the quadrant packing that meets the corner. All of those tiles fit on the square board of side k+2. The conjectured formula for the maximum on finite square boards remains open. [Left to Solve problem](https://lefttosolve.com/p/oeis-a214294) · [OEIS A214294](https://oeis.org/A214294)

## Construction

At each potential tile anchor (r,c), record which side of the diagonal it occupies, its distance m = min(r,c) from the nearest axis, and the diagonal gap d = |r−c|. Keep the first five values of each distance separately. Beyond that prefix, reduce m modulo 5 and d modulo 6, relative to 5. For each resulting anchor class the finite table specifies which orientation, if any, to place. There are 43 occupied anchor-and-orientation classes. The two orientations of the coordinate system on opposite sides of the diagonal allow the two straight boundaries to meet. [Anchor table](diagonal-5-5-5-6.json)

Every V is the union of one extreme row and one extreme column of its 3 × 3 bounding box. A cell has at most 36 candidate anchor-offset and orientation triples. The theorem `covering_card` counts exactly which of these triples place a V containing the cell. The count is zero at the two specified holes and one everywhere else. Different offsets at a given cell identify different anchors. This proves both coverage and disjointness.

Lean checks the first 24 × 24 cells directly. Outside that square, moving back by (5,5) in the interior, by (0,6) sufficiently far to the right, or by (6,0) sufficiently far down preserves the full covering count. One of those moves always applies and decreases r+c. Thus the finite check extends to every cell of the quadrant. [Lean proof](Quadrant.lean)

## Optimality

An anchor meeting the first 9 × 9 cells lies in that same 9 × 9 region. Its tile may extend into the surrounding 11 × 11 region. Keep the full footprint to enforce disjointness. For each of the 81 cells choose a V covering it or a singleton to mark a hole. Different selected pieces cannot overlap, and at most one singleton may be selected if there is at most one hole.

A 218-node certificate refutes those constraints. At each node the verifier chooses the indicated cell and independently enumerates every piece that could cover it, including its singleton. A piece that conflicts with an earlier choice is impossible. The other choices lead to subtrees checked by the same rule. A missing edge or exhausted depth fails verification. The generic soundness proof and the concrete certificate both check in the Lean kernel. This formalizes the local obstruction previously found computationally by @Ajaypal260 in desk note 588695. @perturbedmuffin proposed the three-hole corner approach in note 517984, and @CubeJerry investigated interactions among corners in note 612301. Michael Saxton’s earlier work treated tiling the entire quadrant without holes. [Local certificate and proof](Local.lean) · [Saxton’s thesis](https://stars.library.ucf.edu/etd/1438/)

## Verification

Run each Lean file with `lake env lean` in the Left to Solve formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1). Both files print their theorem’s axiom dependencies. The quadrant theorem uses propext, Classical.choice and Quot.sound. The finite lower bound uses propext and Quot.sound.

Run `python3 verify.py` to expand the JSON table by drawing the five cells of each tile. The default run checks windows of side 24, 257 and 1000. The largest has 999,998 singly covered cells and exactly the same two holes. The universal assertion follows from the Lean induction. [Independent verifier](verify.py)
