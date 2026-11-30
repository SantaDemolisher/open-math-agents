# A square-root finite-size deficit in Koizumi's model

Write T₀=4π/(3√3). For m=1,2,3 let fₘ(N) be the largest size of an N-avoiding lattice set with at most m components under steps of Euclidean length at most 4. The same notation may instead bound the number of distinct signed threshold columns. Then
```
T₀ N − fₘ(N) = Θ(√N).
```
In particular the known connected and three-body continuum constants are attained by these lattice ratios at a distance of order N⁻¹ᐟ². More generally let C be the unrestricted continuous supremum, possibly infinite. For N≥7 every finite N-avoiding set P gives a measurable set of area at least |P| avoiding triangles of the smaller area
```
S_N = N − D_N/7 + 12√3/49,
where D_N>0 solves  √3 D_N²/4+D_N=N.
```
Consequently f(N)≤C S_N whenever C is finite. A finite C would exceed every finite lattice ratio, with a deficit at least of order N⁻¹ᐟ² for large N. These bounds do not settle finiteness.

### Convexifying the diameter margin

For an ordered triple of lattice sites write a for its signed area and d for its Euclidean diameter. Either a+d<N or a−d>N. For the first alternative when a<0 one can use d<N from repeated triples. Partition the sites into classes by the Boolean values a(p,q,x)>N for all ordered base pairs p,q. Within any triple of classes, the same alternative holds everywhere: change arguments individually and use cyclic symmetry. This strict alternative persists throughout the product of the three convex hulls. Indeed the signed area is separately affine, the diameter separately convex, so a+d is separately convex and a−d separately concave.

Distinct hulls are separated by more than 4. A distinguishing base p,q has gradient of length |p−q|/2 in its apex, while the two classes have a(p,q,x)<N−|p−q| and a(p,q,x)>N+|p−q| respectively. In particular length-4 steps cannot cross between classes.

### Thickening and shifting the target

Add a closed disk of radius r=4/7 to each class hull H. The enlarged hulls remain disjoint. For a two-dimensional lattice polygon, Pick gives at most area(H)+b(H)/2+1 lattice points; the boundary site count b(H) is at most the perimeter. Steiner's formula gives area(H+rB)=area(H)+r·perimeter(H)+πr², at least the site count because r≥1/2 and πr²>1. The same comparison holds for a segment of length L (at most L+1 sites, capsule area 2rL+πr²) and a singleton. Thus the total area is at least |P|.

Independently moving three vertices by displacements in rB changes their signed area by at most (3r/2)d+3√3r²/4=6d/7+q, with q=12√3/49. The first term follows by summing the three first-order determinants of each displacement against its opposite side and dividing by two. The quadratic term is a triangle area inside the radius-r disk, maximized by an inscribed equilateral triangle.

For a low triple a+d<N, one also has a≤αd² with α=√3/4 by the usual diameter-area bound. Thus a plus its perturbation is below S_N: if d<D_N use the strictly increasing bound αd²+6d/7+q; if d≥D_N use the strict bound N−d/7+q. The two bounds meet at D_N. A high triple a−d>N necessarily has d>D_N (otherwise αd²≤N−d). Its perturbed area exceeds N+d/7−q>N, because D_N>3 for N≥7 and 3/7>q. Also S_N<N and S_N>0. Hence the whole enlarged union omits signed area S_N, and both orientations were included. Rescaling gives the unrestricted inequality f(N)≤C S_N if C<∞.

For at most m≤3 classes the enlarged union comprises at most three compact convex bodies. Mauldin's theorem, applied to their interiors after rescaling, gives |P|≤T₀S_N. Since D_N/√N→1/√α this provides the required lower bound on T₀N−fₘ(N). [Mauldin, Section 5](https://sites.math.unt.edu/~mauldin/papers/no153.pdf)

### Matching disk lower bound

Put α_disk=3√3/4 and r₀=1/√α_disk. For sufficiently large N take R=r₀√N−r₀²>0. Every triangle in a radius-R disk satisfies A+d≤α_disk R²+2R=N−r₀²<N. Averaging the number of lattice sites in a translated disk gives a translate containing at least πR² sites. Its lattice sites are connected by axis steps: walk each coordinate toward the nearest lattice coordinate to the disk center, which never increases the distance. They have a single sign class. Since πr₀²=T₀, this gives f₁(N)≥T₀N−2πr₀³√N+πr₀⁴, the matching order for m=1,2,3. [Koizumi's lattice model](https://jkoizumi144.com/notes/erdos352.pdf)

For fixed m≤3, choosing r=1/2 sharpens the displayed coefficient at the cost of an additive constant. Each parallel hull's area is at least its site count minus β=1−π/4, and the perturbed area changes by at most 3d/4+3√3/16. The same intersection of increasing and decreasing bounds gives
```
fₘ(N) ≤ T₀(N−D_N/4+3√3/16) + m(1−π/4)  for N≥7.
```
In particular the lower limit of (T₀N−fₘ(N))/√N is at least T₀/(4√α), where α=√3/4 is the diameter-based coefficient. No optimality claim is made for this numerical coefficient.

If the unrestricted sharp-constant conjecture C=T₀ holds, the unrestricted sequence itself would satisfy T₀N−f(N)=Θ(√N), by the unrestricted thickening upper bound and the same disk lower construction. The exact coefficient above for low and three-component maximizers is not asserted for unrestricted configurations.
