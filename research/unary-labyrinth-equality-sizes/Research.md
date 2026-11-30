# The equality sizes of the unary labyrinth conjecture

**diptobiswas · 30 November 2026**

Let $a(n)$ be the largest number of distinct reachable sets, starting from one room in a directed graph on $n$ rooms. At time $t$ we count rooms reachable in exactly $t$ steps. Then, for positive $n$,
$$
a(n)=(n-1)^2+2 \quad\Longleftrightarrow\quad n\in\{1,\ldots,19,22,23\}.
$$
At every other size the inequality is strict in the direction $a(n)>(n-1)^2+2$. This proves Rustem Aidagulov's conjecture for the reachable-set definition in the catalogue. A finite integer calculation in the proof can be reproduced with Python's standard library. [OEIS A157656](https://oeis.org/A157656) · [Certificate](check.py)

## Lower bounds

A new start room with one edge into each of several disjoint directed cycles gives at least the least common multiple of their lengths in distinct reachable sets. At time $t+1$ the room in each cycle records $t$ modulo its length. Unused rooms can be isolated. This construction is recorded by Martín Muñoz in the OEIS entry.

| Sizes | Cycle lengths | Distinct sets, at least |
|---|---|---|
| 20, 21 | 3, 4, 5, 7 | 420 |
| 24 through 29 | 3, 5, 7, 8 | 840 |
| 30 through 36 | 2, 3, 5, 7, 11 | 2310 |

For $n\ge37$, put $m=2\lfloor(n-1)/6\rfloor$. The lengths $m-1,m,m+1$ are pairwise coprime, cost $3m\le n-1$ rooms, and give $m^3-m$ sets. Here $m\ge12$ and $n-1\le3m+5$. Expanding at $m=12$ shows $m^3-m>(3m+5)^2+2$.

For the 21 equality candidates, take the cycle on $0,\ldots,n-1$, start at 0 and add the edge from $n-1$ to 1. This is the shortcut graph described in the OEIS entry. At size one use an isolated room. The certificate follows its exact binary masks until the first repeat. It gives $(n-1)^2+2$ distinct sets in every case. The [pinned Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/159348) checks these witnesses and all the strict lower bounds above.

## Periods and the time before repetition

Write $F(S)$ for the set reached in one step from a set $S$. Its orbit is eventually periodic. If its transient (the first time on the eventual cycle) is $T$ and its least eventual period is $p$, it has $T+p$ distinct sets. We use Markowsky's Theorem 3.2. For any relation on $k\ge2$ vertices the sequence of positive Boolean matrix powers has index at most $W(k)=(k-1)^2+1$. Hence every initial set has transient at most $W(k)$. The bound $W(1)=1$ follows by inspection. [Markowsky, *Bounds on the Index and Period of a Binary Relation on a Finite Set*, pp. 253–259](https://doi.org/10.1007/BF02194943) · [Digitized article](https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN001251775)

Call a strongly connected component cyclic if it contains a directed cycle. In a cyclic component the gcd $b$ of the positive return lengths at any vertex is independent of the vertex. Indeed, fixed paths from one vertex to a second and back let us insert any closed walk at the second. Subtracting the two return lengths shows divisibility at the first, and exchanging the vertices gives equality. Call $b$ the cyclicity. All sufficiently large multiples of $b$ occur as return lengths at each vertex. To see this, fix one return length $d$. The residues of return lengths (including zero) modulo $d$ form a submonoid of a finite group, hence the subgroup of multiples of $b$. Choose one representative return walk per residue and append copies of the walk of length $d$.

Start at a cyclic vertex $v$ in a component of size $h$ and cyclicity $b$ in a graph on $k$ vertices. Choose a simple return cycle through $v$, of length $d\le h$. Since $b\mid d$, also $d\le b\lfloor h/b\rfloor$. The sets reached at times $0,d,2d,\ldots$ are nested, by prepending the return walk. At least $b-1$ vertices are absent from every one of these sets. Take the vertices after $1,\ldots,b-1$ steps on the simple cycle. A walk of length divisible by $d$ to its $j$-th vertex, followed by the last $d-j$ edges, would give a return length incongruent to $0$ modulo $b$. The nested sets start with one vertex, have size at most $k-b+1$, and stabilize after at most $k-b$ strict inclusions. Equality at two consecutive multiples of $d$ makes the subsequent orbit periodic. Its transient is therefore at most $d(k-b)$. Its least period divides every return length, by the same nesting argument applied to that length. In particular it divides $b$.

For an arbitrary initial subset of a graph on $k$ vertices let $z$ count the vertices outside cyclic components. A walk enters its first cyclic component within $z$ steps or ends after fewer than $z$ steps. Decompose reachable sets as finite unions over the first cyclic vertex and its entry time. From that point the unrestricted suffix is a singleton orbit of the preceding kind. If the cyclic components have sizes $h_i$ and cyclicities $b_i$, this proves
$$
T\le \min\left(W(k),\ z+\max_i b_i\lfloor h_i/b_i\rfloor(k-b_i)\right),\qquad
p\mid \mathop{\rm lcm}_i b_i.
$$
For a graph with no cyclic component the eventual set is empty by time $k$. In using the displayed bound, a union of sequences that are periodic by time $T$ is periodic by time $T$ with their common multiple. Its least eventual period also applies from $T$, since every position from then on repeats arbitrarily far in the tail.

## The upper bounds at the candidate sizes

Size one is immediate. If the initial room is cyclic, let $b$ be the cyclicity of its component. For $b=1$ its orbit has period one, so Markowsky gives at most $W(n)+1$ distinct sets. For $b\ge2$ the singleton bound gives at most $n(n-b)+b\le(n-1)^2+2$.

Now let the start room be acyclic and put $N=n-1$. After its first step no walk can return there. The remaining orbit starts at a subset of a graph on $N$ vertices. It suffices to prove $1+T+p\le N^2+2$.

The finite test in the certificate runs through each possible $z$ and a component $(h,b)$ attaining the maximum in the transient bound. The remaining cyclicities have sum at most $N-z-h$, since each occupies at least its own cyclicity in vertices. To enumerate the possible least common multiples with budget $B$, include 1 and then $\operatorname{lcm}(j,q)$ for every $1\le j\le B$ and every previously obtained $q$ with budget $B-j$. Test each divisor $p$ of $\operatorname{lcm}(b,q)$. The second implementation independently enumerates complete multisets of component sizes and cyclicities. Both computations leave exactly the following cases.

| Number of rooms $n$ | Least periods $p$ still requiring a bound |
|---|---|
| 2 through 19 | none |
| 22, 23 | 420 |

## Period 420

Here $N=21$ or 22. Call a vertex saturated if it occurs at every sufficiently large time. The set of saturated vertices is forward closed, and each strongly connected component lies wholly inside or outside it. Discard unreachable vertices and saturated vertices. Every walk to a remaining vertex stays outside the saturated region, so its membership sequence is unchanged. The discarded coordinates are eventually constant. Thus the remaining reachable cyclic components have cyclicities whose lcm is divisible by the least period $420=3\cdot4\cdot5\cdot7$.

Select a component for each of the prime powers $3,4,5,7$ whose cyclicity it divides. These components are distinct. Combining two of the prime powers in one cyclicity costs at least five extra vertices over their separate sizes, while $e=N-19\le3$ extra vertices are available. More explicitly, for any block of at least two of these pairwise coprime factors, their product exceeds their sum by at least five, and adjoining further factors only increases the difference. The four selected components occupy at least 19 vertices of the original $N$-vertex graph.

No walk visits two selected components of coprime cyclicities. If it did, fix a walk from the initial subset through the first into the second. Delaying in both components gives every sufficiently large length at the endpoint, because both cofinite sets of multiples of the two coprime cyclicities can be added to that walk. The endpoint would be saturated. This contradicts its selection.

Each selected cyclicity equals its assigned factor, with just one possible exception: with $N=22$ the factor 3 may be supplied by cyclicity 6. All other increases cost more than three vertices. Thus every walk visits at most one selected component except possibly the pair of cyclicities 4 and 6. Partition the possible walks by the selected components they are allowed to visit. Their union is the full orbit, and each such family is the orbit in the induced graph obtained by retaining the corresponding selected components and all unselected vertices, starting with the surviving part of the initial subset.

If just the component assigned factor $b_0$ is retained, the induced graph has at most $u=b_0+e$ vertices. There are at most $e$ acyclic vertices. For a start in the retained component the singleton transient is at most $u(u-b_0)\le ue$. For a start in any other cyclic component the simple return length is at most $e$, since all vertices outside the selected component cost at most $e$. Its transient is again at most $ue$. The arbitrary-subset bound now gives a transient at most $e+e(7+e)$. Walks with no selected component are included in these induced graphs. When $N=22$ and both 4 and 6 are retained, the four selected cyclicities already cost all 22 vertices. The induced graph has ten vertices, no acyclic vertex, and transient at most $\max(4(10-4),6(10-6))=24$.

Taking the union gives $T\le20$ for $N=21$ and $T\le33$ for $N=22$. Since $p=420$, the totals including the starting room are at most 441 and 454, respectively. Both lie below $N^2+2$. This completes the upper bounds and the classification.

Run `python3 check.py --independent` to reproduce both finite upper-bound enumerations and the lower witnesses. The SCC upper-bound argument is given here in mathematical prose. The upstream Lean reduction verifies the lower bounds and leaves the two finite upper-bound statements as hypotheses.
