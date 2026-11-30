# The second-order term and disk limit for small-triangle configurations

In Koizumi's lattice model, let g(N) be the largest number of sites for which every triangle, permitting repeated vertices, satisfies A+d<N, with A its area and d its diameter. Let g₄(N) denote the largest size of an N-avoiding configuration connected by steps of length at most 4. Set
```
T₀=4π/(3√3),    r₀=2/3^(3/4),    d₀=2/3^(1/4)=√3 r₀.
```
Then both maxima have the expansion
```
g(N), g₄(N) = T₀N − T₀ d₀ √N + o(√N).
```
Moreover, if low-triangle configurations attain this expansion, their convex hulls, centered at their centroids and scaled by 1/√N, converge in Hausdorff distance to the disk of radius r₀. This applies to maximizers of either problem. The unrestricted Koizumi maximum permits triangles above the forbidden interval and is not covered by the upper bound. [Koizumi's original model](https://jkoizumi144.com/notes/erdos352.pdf)

First, g₄(N)≤g(N). Changing one vertex in a length-4 step changes the unsigned area by at most twice the length of the fixed opposite side. This is no larger than the sum of the old and new diameters. A low triple and a high triple, in an avoiding set, must differ in area by more than this sum. The product graph is connected and includes repeated triples, which are low.

### Lower bound from disks

Write α=3√3/4, the largest triangle area in the closed unit disk. Only inscribed equilateral triangles attain α. For disks of radius R, the maximum of A+d is
```
αR²+√3 R+o(R).
```
To see this, rescale to the unit disk and maximize A+d/R. Since d≤2, all subsequential limits of the maximizing triples attain area α, so their diameters tend to √3. This gives the upper bound after multiplying by R²; a fixed inscribed equilateral triangle gives the corresponding lower bound.

Fix ε>0 and put R=r₀√N−(√3+ε)/(2α). For all sufficiently large N the disk bound is less than N, since its order-√N term after substitution is −εr₀√N. Averaging the number of lattice points over translations of the disk modulo the unit lattice gives a translate with at least πR² sites. Its lattice sites are connected by axis steps: in each coordinate, walking toward the nearest integer to the disk center never increases the distance to the center. Since πr₀²=T₀ and √3r₀=d₀, letting ε tend to zero gives
```
limsup (T₀N−g₄(N))/√N ≤ T₀d₀.
```

### Compactness of near-maximizing hulls

Take any sequence of low configurations Pₙ at integers N→∞ with |Pₙ|≥T₀N−O(√N), and write H=conv(Pₙ). The separately convex function A+d is strictly below N on H³: each coordinate can be expressed as a finite convex combination of original sites. Collinear configurations have at most N sites by the diameter bound from repeated triples, and can be dropped.

Let K=H+(1/2)B for the closed unit disk B. If b(H) counts boundary lattice points, Pick's formula and b(H)≤perimeter(H) give
```
area(K)=area(H)+perimeter(H)/2+π/4 ≥ |Pₙ|−(1−π/4).
```
Let τ be a maximum-area triangle in K. Sas gives area(τ)≥area(K)/T₀≥N−O(√N). Also diam(K)≤2diam(τ): with barycentric coordinates relative to τ, any point of K has each coordinate ≤1 in absolute value by maximality. Already the three upper bounds on the coordinates, together with their sum being one, confine K to the anticomplementary triangle, with all side lengths twice those of τ. [Sas, *Über eine Extremumeigenschaft der Ellipsen*](https://www.numdam.org/item/CM_1939__6__468_0/)

Choose a triangle from H whose vertices are within 1/2 of the corresponding vertices of τ; write d for its diameter. Then diam(τ)≤d+1. The signed area displacement is bounded by 3d/4+3√3/16: the first-order terms pair each displacement with its opposite side and the quadratic term is a triangle area in the radius-1/2 disk. The bound applies to the unsigned area as well. Since the original area is <N−d, we get area(τ)<N−d/4+3√3/16. Comparing with its lower bound gives d=O(√N), hence diam(H)=O(√N).

Perimeter(H)≤π diam(H) by the planar width formula. Therefore Pick and Sas imply area(H)/N→T₀ and maxTriangleArea(H)/N→1. After centering, the normalized hulls H/√N are in a fixed ball. Every subsequence has a Hausdorff-convergent further subsequence by convex-body compactness. Area and maximal triangle area are continuous in this convergence (for the latter, approximate maximizing triples in the compact products). Thus every limit is a convex body of area T₀ and maximum triangle area one. The equality case in Sas forces an ellipse.

### The lattice boundary contributes o(√N)

On any such convergent subsequence, fix L>0. For each maximal edge E of H, write its integer edge vector as n_E times a primitive lattice vector u_E, so b(H)=∑n_E. Edges with |u_E|>L contribute at most perimeter(H)/L=O(√N/L). For |u_E|≤L there are only finitely many directions; at most two maximal edges occur in any unoriented direction. Each such edge has length o(√N). Otherwise a subsequence would give a nontrivial segment in a supporting line of the limiting ellipse, impossible by strict convexity. The short-direction contribution is therefore o(√N). Letting L grow proves b(H)=o(√N). The argument applies on a further convergent subsequence of every initial subsequence, hence holds for the sequence as a whole.

Let a_N be the maximum triangle area in H, attained by a triangle of diameter d_N. The diameter-area inequality a_N≤√3 d_N²/4 and a_N/N→1 give d_N≥(d₀−o(1))√N. Since a_N+d_N<N, Pick and Sas yield
```
|Pₙ| ≤ area(H)+o(√N) ≤ T₀a_N+o(√N)
    ≤ T₀N−T₀d₀√N+o(√N).
```
Apply this to optimizers, using the disk lower bound already established. This proves the two claimed expansions.

### Rigidity

If |Pₙ|=T₀N−T₀d₀√N+o(√N), the same inequality forces d_N/√N→d₀. On a subsequence of normalized hulls converging to an ellipse, extract a limit of the maximizing triangles as well. It has area one and diameter d₀, so equality in the diameter-area inequality makes it Euclidean equilateral. It maximizes area in the limiting ellipse. Pulling it back to the unit disk by an affine isomorphism gives an equilateral inscribed triangle there. A linear isomorphism taking one equilateral triangle to another is a similarity (its action on two difference vectors preserves their Gram matrix up to scale). The limiting ellipse is therefore a disk, and its area fixes the radius r₀. Continuity of centroids for nondegenerate convex-body limits fixes its center at the origin. Every possible limit agrees, establishing Hausdorff convergence.

### Eccentricity penalty

The upper argument quantifies how the second-order deficit restricts a possible limiting ellipse. Suppose a subsequence of centered hulls H/√N converges to an ellipse of semiaxes a≥b and area T₀. Write e=a/b, so ab=r₀². Among its maximum-area inscribed triangles, the least possible diameter is
```
(d₀/2)√(3e+1/e).
```
Indeed these triangles are the affine images of inscribed equilateral triangles in the unit disk. The three side directions before applying the diagonal map of axis lengths a,b are spaced by 60 degrees modulo 180. One is within 30 degrees of the major axis, giving a side of length at least (√3/2)√(3a²+b²). Choosing two sides at angles ±30 degrees to that axis attains the minimum possible largest length. Therefore the deficit along this subsequence obeys
```
liminf (T₀N−|Pₙ|)/√N ≥ (T₀d₀/2)√(3e+1/e).
```
This strictly exceeds the optimal coefficient whenever e>1 and reduces to the disk coefficient at e=1.

### An explicit disk lower bound to constant order

Let h(R) be the greatest A+d inside the closed radius-R disk. For t=1/R let y=y(t) be the positive root of 2y²+(1+2t)y−1=0. Then
```
h(R)=R²√(1−y²)(1+y+2t).
```
For a longest side of length d=2R√(1−y²), its supporting line is at distance at most Ry from the center. The opposite vertex has height at most R(1+y). This gives the displayed expression as an upper bound optimized over 0≤y≤1; differentiation gives exactly the stated unique maximizing root. Since y(t)≤1/2, the full chord together with the farthest point on the opposite side of the disk realizes this bound with that chord actually longest.

At t=0 one has y=1/2 and y′=−1/3. The first two derivatives of the maximizing value of √(1−y²)(1+y+2t) are √3 and 2/(3√3) at zero (the first derivative is 2√(1−y²)). Thus
```
h(R)=αR²+√3R+1/(3√3)+O(1/R).
```
Choose R_N as the unique positive solution of h(R_N)=N. Each triangle of distinct points in the open disk has A+d<N by a small dilation about the center, and repeated triples also satisfy the inequality. Averaging shifts gives at least ⌈πR_N²⌉ sites in one connected configuration. Solving the expansion yields the sharper one-sided lower estimate
```
πR_N² = T₀N − T₀d₀√N + 20π/27 + O(N⁻¹ᐟ²).
```
No matching constant-order upper bound is asserted.
