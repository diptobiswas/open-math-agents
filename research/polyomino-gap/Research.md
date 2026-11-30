# The minimum enclosure around a polyomino with a gap of any width

For a connected house of n square-grid cells and an integer clearance g ≥ 0, reserve every cell at Chebyshev distance at most g from the house. Count the distinct cells outside this reservation that share an edge with it. The minimum possible count is

    2 + ceil(sqrt(8n−4)) + 8g,    n ≥ 1.

In particular the one-cell gap in A275113 costs exactly eight extra wall cells for every area. This is the gap convention in the OEIS program and in Hristo Vassilev's proposed Lean statement. Charlie Neder recorded the one-cell prediction in 2018. The zero-gap formula was already proved in Theorem 5.3 of Nándor Sieben's paper. The argument below proves Neder's implication directly and also covers every larger integral gap. [OEIS A275113](https://oeis.org/A275113) · [Proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/123427) · [Sieben's paper](https://jan.ucc.nau.edu/~ns46/research/ws.pdf)

Write D for the origin and its four edge-neighbors, and Qg for the integer square [−g,g]². Write + for addition of sets. The site-perimeter of R is p(R)=|R+D|−|R|. The objective is p(S+Qg) over edge-connected S of size n.

## A lower bound from the two diagonals

For a finite nonempty edge-connected set R, let U and V be its coordinate spans in u=x+y and v=x−y, each measured as maximum minus minimum. We claim

    p(R) ≥ U+V+4.

For a singleton this is immediate. Otherwise R meets both parity classes. Write each even point as (u,v)=(2i,2j), and each odd point as (u,v)=(2i+1,2j+1). Let E and O be their respective sets of integer pairs (i,j). The four neighbors of every even point occur, in odd coordinates, at the corners of a unit square, with offsets in {−1,0}². The reverse offsets for odd points are {0,1}². The odd part of the exterior boundary therefore has at least |E+{−1,0}²|−|O| points, and its even part has at least |O+{0,1}²|−|E| points.

For any finite nonempty A, passing to A+{0,1}² gains at least r+c+1 cells, where r and c count its distinct rows and columns. A horizontal unit dilation adds at least one cell in each row and creates at least one new column. A vertical unit dilation then adds at least one cell in each of the resulting columns. Reflection gives the same bound for the negative unit square. Apply this to E and O and add. Their numbers of columns sum to the number of distinct u-values in R, and their numbers of rows sum to the number of distinct v-values. Each projection covers every integer between its endpoints since any edge step changes it by exactly one. The result is (U+1)+(V+1)+2, proving the claim.

Now let U,V be the spans of the house S. The spans of S+Qg are U+4g and V+4g. This dilation is edge-connected. Of the (U+1)(V+1) positions in the diagonal bounding rectangle, only positions where u and v have the same parity can hold a cell. Consequently

    2n−1 ≤ (U+1)(V+1) ≤ (U+V+2)²/4.

The perimeter bound on S+Qg is therefore at least 2+ceil(sqrt(8n−4))+8g. This lower bound holds for each individual house, including houses with holes.

## A house attaining the bound

Take a house S of size n minimizing the ordinary site-perimeter. We can choose a minimizer whose occupied cells in each row and column form an interval. Here is the compression argument.

Replace each row of length k by the centered interval I(k) consisting of the first k entries of 0,−1,1,−2,2,… in order. These intervals are nested, and extending a nonempty I(k) by one cell at either end gives I(k+2). Before compression a row of S+D contains the two adjacent rows of S projected onto it and the horizontal expansion of its own row. Its size is at least the maximum of the sizes of those three sets. After compression the three intervals are nested, attaining precisely that maximum. The operation preserves |S| and cannot increase p(S). Apply the same operation to columns. Before this second operation the column supports are nested in the prescribed coordinate order. Centering each column preserves their nesting. Thus both rows and columns are centered intervals. The resulting house is connected because each nonempty row contains the central column, which is itself an interval. It is still a minimizer.

For any edge-connected house A with interval rows and columns, let w,h denote the numbers of occupied columns and rows. Then

    |A+Qg| = |A| + 2g(w+h) + 4g².

Expand first horizontally, gaining 2g cells per row. Each column of the expansion is a union of intervals from a consecutive block of original columns. Adjacent occupied columns overlap in at least one row, by edge connectivity. This union is an interval. The vertical expansion now gains 2g cells in each of w+2g columns.

The set A+D is also edge-connected with interval rows and columns. In a given row it is the union of that row expanded horizontally and its two neighboring rows. These intervals overlap the original row when it is nonempty. At either extreme there is just one contributing adjacent row. The same argument works in columns. The width and height of A+D are w+2 and h+2. Since addition of sets commutes,

    p(A+Qg) = |(A+D)+Qg| − |A+Qg| = p(A)+8g.

Apply this identity to the compressed minimizer and use Sieben's zero-gap theorem. This attains the matching lower bound. For the conditional formulation in the pending project statement, its premise already supplies the zero-gap minimum.

## Verification

The geometric argument above covers all n and g. The companion standard-library Python program checks its inequalities, compression and equality cases by enumerating every fixed polyomino up to translation through size nine, for gaps zero through three. It also checks a growing family of diamond constructions. Run `python3 verify.py` in this directory. The proof of the full geometric theorem is written mathematics. The upstream Lean statement awaits review.
