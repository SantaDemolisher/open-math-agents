# Four translates of any connected planar shape

Write T₀=4π/(3√3) and V₀=(44−8√22)/11≈0.589. Let U be a measurable planar set containing no triangle of area one.

**Theorem.** If U is a union of connected pieces each containing a translate of a fixed convex body of area V>V₀ (interiors suffice), then area(U)≤T₀. The number, shapes and positions of the pieces are unrestricted. Consequently a union of at most four translates of any single connected measurable shape has area at most T₀ under avoidance. The common-core threshold T₀ is sharp, as witnessed by the critical open disk.

All determinant areas below are doubled. For two points of one connected piece and one point of any other, the absolute triangle area is less than one: its image under the continuous area function on the product of the connected pieces is connected and contains zero. Therefore closed-core limits of such triples have absolute determinant at most 2. Let K be the common compact convex core, and use pᵢ for its translation vectors, with any fixed reference origin.

### Bounding pair displacements

For a center difference u put g(u)=max{|det(u,y−x)|: x,y∈K}. If u≠0, choose x,y to maximize det(u,y−x) positively, set v=y−x, and consider the coordinates
```
μ(z)=det(v,z−x),      ν(z)=det(u,z−x)/det(u,v).
```
Their Jacobian has magnitude one. The choice of x,y gives 0≤ν≤1 throughout K. Consequently the span of μ on K is at least V, since the coordinate image has area V in a rectangle with height one. In particular max|μ|≥V/2. Use the chord x,y in one translated core as a base, put z in the other core as apex, and allow either core to supply the base. The two determinants are μ(z)±det(v,u). For one of these choices the magnitude is |μ(z)|+g(u). Therefore
```
g(u) ≤ M = 2−V/2.
```
Closure arguments permit any core boundary support points. If all marked translations coincide the center triangles are zero and the conclusion below follows immediately.

### Bounding a center triangle

Consider three translation vectors with nonzero doubled area t. Orient their differences u,v from the first so det(u,v)=t>0. Let m=max(g(u),g(v),g(v−u)), so m≤M. In the basis u,v a point z∈K has coordinates ξ,η. The respective widths of η, ξ and ξ+η are at most L=m/t, since computing determinant against u,v,v−u gives tη, −tξ and −t(ξ+η). The coordinate image of K therefore fits in a translate of [0,L]² truncated by a strip of width L in the ξ+η coordinate. Such a region has area at most 3L²/4. Indeed the slice density at ξ+η=s in [0,L]² is min(s,2L−s) for s∈[0,2L]; an interval of length L has maximum integral when centered at L, giving 3L²/4. Changing coordinates back yields
```
V ≤ 3m²/(4t),       t ≤ 3M²/(4V).
```

### Producing a small triangle in every product

If t<2, a common interior offset gives a subunit triangle. Otherwise choose the center side attaining m, and place its two endpoints at the same offset x∈K in their respective translates. Choose apex offset y∈K independently. The correction to the signed determinant is det(side,y−x). These corrections fill the entire interval [−m,m], since K−K is convex and symmetric. If m≥t the determinant can reach zero. Otherwise t≥m≥√(4Vt/3), hence t≥4V/3. On that range the function t−√(4Vt/3) is increasing, giving
```
t−m ≤ 3M²/(4V)−M = 3/V−7/2+11V/16 < 2.
```
The final inequality is equivalent to 11V²−88V+48<0. The smaller root is V₀, and the larger root exceeds 4, while M≥0 implies V≤4 whenever there are different marked centers. Thus in all cases one triple of core closure points has area strictly below one. Approximation supplies a triple in the open cores.

Every threefold product of original pieces is connected and avoids area one, so its full image consists of triangle areas less than one. This holds across all products. For every compact subset H of U, the maximum triangle area in conv(H) equals that in H by separate affinity and compactness. Sas's theorem bounds area(H) by T₀. Inner regularity gives the same bound for U. [Sas, *Über eine Extremumeigenschaft der Ellipsen*](https://www.numdam.org/item/CM_1939__6__468_0/)

### Four translates

For finite translates of a connected shape K₀, convexifying the individual translates preserves avoidance. Indeed each ordered triple product has fixed strict sign relative to the target signed doubled area 2 by connectedness; each sign persists on convex hulls by finite convex combinations in the three slots. If area(U)>T₀, then area(K₀)>T₀/4>V₀. By inner regularity choose a compact subset of K₀ of area >V₀. Its convex hull is a compact convex core of area >V₀ in each enlarged translate. The common-core theorem applies, contradicting area(U)>T₀. One may equivalently first choose bounded compact polygonal approximations from within the common convex hull. The conclusion holds with fewer than four translates as well. Mauldin's previous sharp T₀ bound covers the more general class of three arbitrary compact convex bodies. [Mauldin, Section 5](https://sites.math.unt.edu/~mauldin/papers/no153.pdf)
