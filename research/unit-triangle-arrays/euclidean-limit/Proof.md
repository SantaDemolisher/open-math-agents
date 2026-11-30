# An exact asymptotic constant for Koizumi's lattice model

Let C be the supremum, in [0,∞], of the Lebesgue areas of measurable planar sets containing no triangle of area one. For each positive integer N, let f(N) be the largest size of a finite integer lattice set P such that every triple, allowing repeated vertices, satisfies |A−N|>d, where A is its unsigned area and d its largest side length. The maximum exists because repeated triples imply diam(P)<N. Koizumi's Theorem 2 gave the qualitative equivalence between the boundedness of f(N)/N and the finiteness of C. [Koizumi, *Triangles in a Planar Measurable Set*](https://jkoizumi144.com/notes/erdos352.pdf)

**Theorem.** For every N, f(N)/N≤C, and f(N)/N converges to C in the extended reals. In particular its supremum and limit agree. More precisely, replacing every lattice site of an N-avoiding set by its open axis-parallel unit square produces a measurable set of area exactly |P| that still avoids triangle area N.

### Unit squares and half-integral extrema

Write a(p,q,x) for the oriented triangle area. For every lattice triple, either a+d<N or a−d>N. For negative a the first inequality follows from d<N. Fix one such triple. Allow each of its three vertices to move independently in the square [−1/2,1/2]² centered at that vertex, and write a′ for the new signed area.

Let w and h be the coordinate spans of the original triangle. Expanding its determinant, the linear part of the signed area change is a sum of three displacements paired by the determinant with the opposite side vectors and divided by two. Each displacement has both coordinates at most 1/2 in absolute value. The total change from this part is therefore at most one quarter of the sum of the three Manhattan side lengths. This sum is 2(w+h), since the total variation of three cyclic scalar coordinates equals twice their span. In particular the linear change is at most (w+h)/2≤d. The quadratic part is the oriented area of the displacement triangle. Its absolute value is at most 1/2 since the three displacements lie in a unit square and separately affine extrema occur at the corners. Thus |a′−a|≤d+1/2.

At corners of all three squares the perturbed vertices belong to a single translate of the integer lattice; consequently every corner value a′ is a half-integer. In the low case a+d<N gives a′<N+1/2 and therefore a′≤N at all corners. The original center triple has signed area a<N, so at least one of the 64 corner values is strictly less than N: their mean is a by separate affinity. For three points in the open squares, each is a convex combination of all four corners with strictly positive coefficients. Separate affinity expresses the resulting area as a convex combination of all 64 values with strictly positive weights, hence it is strictly less than N. The high case reverses all inequalities. This reasoning includes any coincidences among the original sites, since the displacements are independent. Permuting two vertices covers both orientations of area N.

The open unit cells have pairwise disjoint interiors and total area |P|. Scaling lengths by 1/√N proves the upper bound for every positive integer N. Openness matters: for N=2 the centers (0,0),(1,1),(0,1) are avoiding, whereas corners of their closed cells can form a triangle of area 2.

### Convexification of the sign classes

Partition P by the Boolean vectors recording a(p,q,x)>N for every ordered base p,q in P. If two vectors differ at a coordinate, their respective classes lie in a(p,q,x)<N−|p−q| and a(p,q,x)>N+|p−q|. The corresponding bounding lines are separated by distance 4, since the gradient in x has length |p−q|/2. Thus every step of length at most 4 stays inside one class.

For any ordered triple of classes the sign relative to N is the same throughout its product: change one vertex at a time and cycle the arguments to place that vertex last. The unit-square argument preserves this sign for all triples in the corresponding unions of open squares. Taking the convex hull of each union preserves its strict inequality by separate affinity, using finite convex combinations in each argument. Each resulting hull is open and convex, and the combined union contains all unit cells and still omits area N. Different class hulls are disjoint because thickening by the unit square changes each projection by at most √2/2. Thus if there are at most m classes one obtains at most m bounded open convex sets of total area at least |P|. To obtain compact convex bodies when defining a supremum, shrink each body toward an interior point by any factor less than one and take its closure. This preserves avoidance and approximates the area from below.

In particular if P is connected by steps of length at most 4, all sites lie in one class and the enlarged body is convex. Its triangle areas form an interval containing zero and omitting N. Sas's inscribed-triangle theorem then bounds its area by T₀N, where T₀=4π/(3√3); one can apply the theorem on compact convex bodies inside it. [Sas, *Über eine Extremumeigenschaft der Ellipsen*](https://www.numdam.org/item/CM_1939__6__468_0/)

### Sampling an avoiding continuum set

For any finite s<C choose a compact avoiding set K of area greater than s, by truncation and inner regularity. Write D=diam(K) and δ=min over K³ of |A−1|>0. For each positive integer N take every lattice site whose closed centered unit cell meets √N K. The cells cover √N K and overlap only on null boundaries, giving at least N·area(K) sites. For any three chosen sites choose corresponding points of √N K in their cells. The signed and unsigned area perturbations are each at most √N D+1/2, by the square displacement estimate above; the site's triple diameter is at most √N D+√2. Hence the sites are N-avoiding whenever
```
Nδ > 2√N D + 1/2 + √2.
```
This proves f(N)>sN for every sufficiently large N with an explicit sufficient threshold. Since s<C was arbitrary the extended-real limit follows. Taking K to be a closed disk of area arbitrarily close to T₀ from below gives the sharp connected lower slope by the tile-connectivity argument below.

This establishes an equality of extremal constants. Whether the common value is finite remains the original open question.

### Up to three classes

If P has at most m connected components under steps of length at most 4, there are at most m sign classes, since an edge cannot cross between classes. More generally it suffices to count distinct sign vectors, with no connectedness restriction on a class. Thus for m≤3, Mauldin's sharp continuum bound for the interiors of at most three compact convex bodies gives |P|≤T₀N: rescale the enlarged open convex bodies. The disk examples give sharp asymptotic slope. In particular an N-avoiding configuration above T₀N would need at least four sign classes whose original lattice hulls are separated by more than 4. [Mauldin, Section 5](https://sites.math.unt.edu/~mauldin/papers/no153.pdf)

### A component-count refinement

For each m≥1 let Cₘ be the supremum of the areas of unions of at most m compact convex sets avoiding unit area. Let fₘ(N) maximize the size of an N-avoiding lattice set with at most m connected components for steps of length at most 4. Then fₘ(N)/N≤Cₘ for every N and fₘ(N)/N→Cₘ. The conclusion is identical if the lattice restriction instead allows at most m distinct sign vectors.

The upper bound follows from the classwise convexification of the unit cells. For the lower bound choose any compact union K of at most m avoiding convex bodies having area greater than s. Cover √N K by the same occupied closed unit cells. For any connected compact piece L, the finite graph of cells that meet L, with adjacency when the closed cells intersect, is connected: otherwise the unions from two groups of graph components are disjoint closed sets, each meeting L, which would disconnect L. Adjacent cell centers are at distance at most √2. The occupied sites thus have at most m graph components and therefore at most m sign classes. The explicit compact-gap estimate applies unchanged. This proves the lower bound for either restriction, and yields a quantitative counterpart for every finite-component continuum variant.


### Anisotropic versions

The unit-square argument only used (w+h)/2≤d, and actually proves the transfer whenever |A−N|>(w+h)/2. Here w and h are the coordinate spans of the triangle. The statement holds for every positive half-integer N, since corner areas and the target lie in the same half-integer lattice. For a negative signed area a=−A the signed low alternative holds: if A+t<N then −A+t<N, while if A−t>N then −A+t<−N, with t=(w+h)/2. Thus no diameter assumption is needed for this variant. Repeated triples bound the Manhattan diameter by 2N, giving finite maxima.

Writing f₁ for the mean-axis-span model and f∞ for the maximum-axis-span model, one has f≤f∞≤f₁≤CN and all three ratios tend to C by the same sampling argument. The determinant version uses the exact bound w+h+1 on corner variation; integer-valued corner determinants permit removing the final 1 for side preservation.
