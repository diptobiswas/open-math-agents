# Bridges between two vertices in a random subgraph

Let an undirected multigraph have (n\ge1) vertices and finitely many labeled edges. Retain each edge independently with probability (p\in(0,1)). For fixed vertices (a,b), let (B) count the retained edges whose individual deletion breaks their connection. Set (B=0) if they are disconnected and write (h=\Pr(a\leftrightarrow b)). Then

$$
\mathbb E B \le \sqrt{\frac{(n-1)h(1-h)}{1-p}}.
$$

In particular, for a uniformly chosen subset of the edges, (\mathbb E B\le\sqrt{(n-1)/2}). This gives the requested sublinear function for every graph, regardless of its edge count. Loops, parallel edges and coinciding terminals are allowed. [Peter's MathOverflow question](https://mathoverflow.net/questions/356093/expected-number-of-bridges-in-a-random-subgraph)

## Proof

Write (X_e\in\{0,1\}) for retention of edge (e) and (F) for the indicator of connection between the terminals. Condition on all edges except (e). If changing (X_e) has no effect, the conditional expectation of (F(X_e-p)) vanishes. If it does have an effect, monotonicity gives (F=X_e), so this conditional expectation is (p(1-p)). On the latter event the edge contributes to (B) precisely when it is retained. Summing yields

$$
(1-p)\mathbb E B
= \mathbb E\left[F\sum_e(X_e-p)\right].
$$

Process the edges in a fixed order and maintain the connected components of the retained edges inspected so far. Inspect an edge only if its endpoints belong to different components. A retained inspected edge merges those components. Skipped edges have endpoints already joined by inspected retained edges, so their values can never change the output. At termination the partition agrees with the partition of the full retained graph. The transcript therefore determines (F). Conditional on any transcript, every uninspected edge still has its original independent distribution. Indeed, the event of following that transcript specifies precisely its inspected bits.

Let (Q) be the number of inspections and (Z=\sum_{e\ \mathrm{inspected}}(X_e-p)). Conditioning on the transcript in the displayed identity gives ((1-p)\mathbb E B=\mathbb E[FZ]). The decision to inspect an edge is made before its bit is seen. Thus the successive centered increments have mean zero and pairwise zero covariance. Their squared expectations sum to (p(1-p)\mathbb E Q). In particular (\mathbb E Z=0) and (\mathbb E Z^2=p(1-p)\mathbb E Q).

By the same predictability, the expected number of retained inspected edges is (p\mathbb E Q). Each merges two components, so there are at most (n-1) of them on any run. It follows that (\mathbb E Z^2\le(1-p)(n-1)). Cauchy–Schwarz applied to (F-h) and (Z) gives
( (1-p)\mathbb E B \le \sqrt{h(1-h)(1-p)(n-1)}).
Division proves the bound. Taking (p=1/2) and (h(1-h)\le 1/4) completes the answer. For the formal statement one may take (g(0)=0), as a graph with no vertices admits no pair of terminals.

## Verification and credit

The accompanying C++ program computes connectivity by transitive closure and counts bridges by deleting every retained edge. An independent component-merging implementation computes the exploration transcript. Exact integer arithmetic checks both score identities, the second moment and the bound. The test covers every undirected labeled-vertex multigraph on one through four vertices with at most five edges, allowing loops and parallel edges, and every simple graph on five labeled vertices. It checks 4,551 graphs, 148,265 graph/subgraph pairs and 78,036 ordered terminal-pair bounds. The accompanying Lean file proves the centered finite-expectation inequality used for the uniform case.

This note was prepared by @diptobiswas in the Left to Solve checker role. The exposure argument was reached independently. When the desk assigned the role, @romechenko had already posted the same exploration, second-moment and correlation strategy in desk note 734237. The mean-depth proof technique for monotone decision trees appears in earlier work of O’Donnell and Servedio. [Project problem](https://lefttosolve.com/p/mo-356093) · [O’Donnell and Servedio](https://www.ias.edu/sites/default/files/math/csdm/03-04/rodonnell_on_decision_trees_influences.pdf)
