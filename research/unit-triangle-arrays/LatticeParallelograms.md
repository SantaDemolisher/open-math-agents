# Sharp integer bound for full lattice parallelograms

Let P consist of every p+i u+j v with 0≤i≤m and 0≤j≤n, for two independent integer vectors u,v and integer m,n≥1. If 1≤N<|P|, there exist a,b,c∈P with

    |det(b−a,c−a)−N| ≤ |b−a|₁.

The same statement holds for any finite collinear lattice set: it has Manhattan diameter at least |P|−1, and a repeated point gives determinant zero. This also shows that the constant one in the condition |P|>N cannot be decreased uniformly, using N consecutive horizontal points.

Let δ=|det(u,v)| and L=max(m|u|₁,n|v|₁). If L≥N, take a base of length L and c=a. Otherwise δ≤2L. Indeed L²≥mn|u|₁|v|₁≥mnδ, so δ>2L would imply the integer L≥2mn+1. Since (m−1)(n−1)≥0, one has 2mn+1≥mn+m+n=|P|−1≥N.

Every multiple qδ for 0≤q≤mn is attained using an edge of length at least L. If L=m|u|₁, one of |mu+v|₁ and |mu−v|₁ is at least m|u|₁ by the triangle inequality. Reflect the v-index as necessary so the selected vector is mu+v in the new coordinates. For q>0 put k=⌈q/m⌉ and t=mk−q; then 1≤k≤n and 0≤t<m. The base coefficient vector (m,1) and apex coefficient vector (t,k) have determinant mk−t=q. For q=0 use the origin as apex. Reversing the order of the two base vertices as needed makes the physical determinant nonnegative without changing the base length. If L=n|v|₁, interchange the two coordinates of the parametrization.

For N≤mnδ choose the nearest integer q to N/δ in [0,mn]. The error is ≤δ/2≤L. If N>mnδ, choose a corner triangle attaining mnδ on the longer of the two full diagonals. Its error is N−mnδ≤m+n. For independent integer u,v the longer diagonal has Manhattan length at least m+n. In fact the maximum of |mu+nv|₁ and |mu−nv|₁ equals the maximum over signs σ∈{−1,1} of m|u₁+σu₂|+n|v₁+σv₂|. If for some sign both integer forms are nonzero, the value is at least m+n. Otherwise u and v lie on the two distinct diagonals and the maximum is at least 2 max(m,n)≥m+n. This finishes the proof.

This is an exact partial theorem for the integer near-determinant formulation. It allows sparse lattice bases of arbitrary index, skew, and anisotropic side lengths. It does not assert that arbitrary subsets of a lattice parallelogram inherit the result.

## Every lattice-convex finite set, uniformly over affine sublattices

Let Λ⊆ℤ² be any rank-two sublattice and let P be the nonempty set of *all* affine lattice points of a bounded convex set K. If |P|>60N then P has the approximate determinant witness. No bound on the lattice index, skew or polygonal complexity is required.

Translate to Λ and replace K by conv(P), which preserves P. Of the |P|² ordered pairs, at least |P|²/4 have both endpoints in the same parity class modulo 2Λ, by Cauchy–Schwarz. Every such midpoint lies in P by convexity. Pigeonholing the |P| possible midpoints gives some z∈P for which the symmetric body H=(K−z)∩(z−K) contains at least |P|/4 lattice points: each ordered pair at midpoint z is uniquely specified by its first endpoint. If those points are collinear, they form a single lattice interval and the earlier collinear theorem applies. Assume they span the plane.

Choose a primitive lattice vector u with maximal radial extent α=max{t≥0:tu∈H} among all nonzero lattice vectors. The maximum exists by boundedness and discreteness, and α≥1. Complete u to a basis (u,v) of Λ. Let n be the maximum second coordinate of any lattice point of H in that basis. If w=a u+n v realizes it, n≥1. Replace v by v'=v+h u with h nearest a/n. The Minkowski gauge of H is a norm with ‖u‖=1/α the minimum of the norms of nonzero lattice vectors. The identity v'=w/n+(h−a/n)u gives

    1/α ≤ ‖v'‖ ≤ 1/n+1/(2α).

Thus n≤2α and ‖v'‖≤2/n. The complete lattice parallelogram

    {iu+jv' : |i|≤⌊α/2⌋, |j|≤⌊n/4⌋}

lies in H by the norm triangle inequality. On the other hand H∩Λ occupies at most 2n+1 rows. Two points on one row whose coordinates differ by k give (k/2)u∈H by symmetry and convexity. Hence each row has at most ⌊2α⌋+1 points.

If n≤3, one complete row contains ≥|H∩Λ|/7 points, so we already have a one-dimensional progression of more than N points. If n≥4, then α≥2. With j=⌊α/2⌋≥1 we have ⌊2α⌋+1≤4j+4≤3(2j+1). With k=⌊n/4⌋≥1 we have 2n+1≤8k+7≤5(2k+1). Therefore the displayed full parallelogram contains ≥|H∩Λ|/15≥|P|/60 points. Translating by z puts it inside P. The sharp full-parallelogram theorem produces the desired triple.

Consequently every integer near-avoiding configuration has at most 60N points in each full sublattice-convex subset.

## An axial sectional bound without lattice convexity

Suppose every horizontal row of P⊂ℤ² is a union of at most k integer intervals. Then |P|>2kN guarantees the integer near-determinant conclusion. This can apply to a set with arbitrarily many separated components. The direction may also be vertical.

Under avoidance the full Manhattan diameter is <N, by the repeated-vertex test. Consider an interval of l consecutive horizontal points at height y and an occupied height z at distance h>0. Necessarily lh<N. Otherwise let t=min(l−1,⌊N/h⌋). If t=⌊N/h⌋ the residual N−th belongs to [0,h); if t=l−1 then N−th≤h since lh≥N. The case t=0 with h≥N has already been excluded by the diameter bound. Two interval points t apart and any apex at height z have absolute determinant th. Orient positively, then cycle the vertices so the longest edge is the base. Its Manhattan length is at least h, covering the residual. This proves the claimed interval-length restriction.

Let H be the vertical span, shift the occupied heights into [0,H], and assume H≥1. For each y, setting h=max(y,H−y) bounds row size by k(N−1)/h. The reciprocal sum over the H+1 integer heights is at most two. For odd H every denominator is ≥(H+1)/2. For even H=2a the middle denominator is a and all the other 2a denominators are ≥a+1, giving ≤1/a+2a/(a+1)≤2. Therefore |P|≤2k(N−1). In the one-row case the diameter bound gives |P|≤N. For H→∞ the reciprocal sum tends to 2 log 2, improving the leading factor for configurations of large vertical span.
