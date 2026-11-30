# Unit-area triangles in full parallelogram arrays of connected translates

For background, Mauldin's 2013 survey, Section 5, treats up to three arbitrary compact convex bodies and proves the sharp disk threshold. The full parallelogram array here permits any finite number of translates, subject to their center geometry. [Mauldin's survey](https://sites.math.unt.edu/~mauldin/papers/no153.pdf)

**Theorem.** Let K be a nonempty connected subset of the real plane. Let u,v be any two vectors, let m,n≥0 be integers, and let U be the measurable union of the translates K+i u+j v for 0≤i≤m and 0≤j≤n. If area(U)>4π/(3√3), then U contains the vertices of a triangle of area exactly one. The translates may overlap. The constant is best possible over this class because one open disk of that critical area avoids unit-area triangles. The component count, lattice spacing, and shape of K are unrestricted.

Write T₀=4π/(3√3), and work with signed double areas det(b−a,c−a). Assume U avoids absolute determinant two. Whenever a triple of translated copies contains one choice of vertices of absolute determinant ≤2, all vertex choices from that triple have absolute determinant <2. The image of their connected Cartesian product under absolute determinant is an interval and omits two. If this holds for every triple of copies, area(U)≤T₀. Indeed, any bounded compact subset has a compact convex hull whose maximum absolute triangle determinant is unchanged by separate affinity, and Sas's inscribed triangle inequality bounds its area by T₀. Inner regularity extends that estimate to U. [Sas, original paper (1939)](https://www.numdam.org/item/CM_1939__6__468_0/)

Put δ=|det(u,v)|. If δmn≤2, choose one fixed k∈K as the offset of all three vertices. Every resulting center triangle has double area ≤δmn: after taking coordinates in the parallelogram, the maximum of the absolute determinant on the rectangle [0,m]×[0,n] is attained at corners and equals mn. This includes collinear arrays and either zero index range. Thus area(U)≤T₀ in this case.

Now assume m,n≥1 and δmn>2. If K itself is collinear, the finite union has area zero. Otherwise choose a noncollinear triple in K. Interpolation along K shows that for any two points a,b∈K and any x∈U one has |det(b−a,x−a)|<2. Taking two independent chords of K traps U in two finite-width nonparallel strips, hence in a bounded set. Put V=area(cl conv K), which is positive and finite, and define the seminorm

    g(w)=sup {|det(w,x−y)| : x,y∈K}.

It is a norm since K contains a noncollinear triple. For independent vectors b,c one has g(b)g(c)≥|det(b,c)| V. In (b,c) coordinates the convex hull of K fits in a rectangle. Its maximum coordinate widths are g(c)/|det(b,c)| and g(b)/|det(b,c)|, so multiplying the two widths by the coordinate Jacobian proves the claim. For any difference w between two translate centers, g(w)≤2: choose two points x,y of K in the first translate and x+w in the second, then apply the repeated-piece determinant bound above. This allows the supremum to be unattained.

Let M=max(mg(u),ng(v)). For each q=0,...,mn one can realize the signed center determinant qδ on a base b satisfying g(b)≥M. If M=mg(u), choose the sign of v so that g(mu+v)≥mg(u); one of the two signs works by the triangle inequality. Reflecting the v-index leaves the array unchanged up to the origin choice. Use base (m,1) in these coefficient coordinates. For q>0 take k=⌈q/m⌉ and t=mk−q. Then 1≤k≤n, 0≤t<m, and apex (t,k) gives determinant mk−t=q. The endpoint q=mn uses (t,k)=(0,n), and q=0 uses the base origin. Swap the two base vertices if needed to make the physical determinant positive. The case M=ng(v) interchanges u and v.

If δ<2M, choose q nearest 2/δ in [0,mn], so |qδ−2|≤δ/2<M. On the chosen base translate its two vertices by the *same* point x∈K and the apex by y∈K. The signed determinant becomes qδ+det(b,y−x). The last term has connected image containing zero, with supremum g(b) and infimum −g(b), since x and y are independently chosen in K. Hence it attains 2−qδ. This contradicts avoidance.

If δ≥2M, use the width inequality with u,v:

    M² ≥ mn g(u)g(v) ≥ mnδV ≥ 2mn M V.

Since 0<M≤2 this yields V≤1/(mn). For m,n≥2, subadditivity gives area(U)≤(m+1)(n+1)V≤9/4<T₀.

If m=1 or n=1, use the larger of g(mu+nv),g(mu−nv) in place of M; call it D. Suppose m=1, the other case being symmetric. Choose the diagonal b=u+nv of larger g-norm after reflecting v if necessary. With base origin and b, every q=0,...,n is realized with apex qv, since det(u+nv,qv)=q det(u,v), including q=n. Thus the same approximation gives a contradiction if δ<2D. Otherwise the two full diagonals have absolute determinant 2mnδ and their norms are ≤D. Consequently

    D² ≥ 2mnδV ≥ 4mn D V.

Here D≤2, so V≤1/(2mn) and area(U)≤(n+1)/n≤2. This proves the theorem in every case.

The proof only uses the connectedness of K, not convexity, closure or individual measurability. All measure bounds use its closed convex hull. The existing Lean theorem TripleTransversals.upper_of_small_triples formalizes the connected-triple step with Sas as an explicit assumption. The lattice representation and width argument here are mathematical proofs, pending formalization.

## Lattice-convex sets of translate centers

**Theorem.** More generally, take any planar lattice Λ of covolume δ>0, and any finite set P consisting of all points of an affine copy of Λ in some convex set. If a measurable set U is the union of K+p over p∈P for a single connected set K, then area(U)>1100 implies a triangle of area exactly one.

We may translate positions so P⊂Λ. If P is collinear, all centers have a common transversal and the preceding small-triple argument gives area(U)≤T₀ under avoidance. If K is collinear its finitely many translates have measure zero. Otherwise use the same quantities V and g as above. The component is bounded, V≤T₀ by Sas and the repeated-piece bound, and g(p−q)≤2 for any p,q∈P.

The parity-core and basis argument of LatticeParallelograms.md uses only lattice coordinates. It shows that P contains either a complete row of at least |P|/28 points, or a full parallelogram Q in a basis of Λ, with positive index extents m,n≥2 and cardinality ≥|P|/60. The first alternative comes from a symmetric core of size ≥|P|/4 on at most seven rows. The second uses the centered parallelogram when n≥4 in that argument. Here m,n denote the final integer index extents of Q, rather than those of the core.

Let H=conv(P). Pick's area formula in lattice units gives area(H)≤δ|P| since H∩Λ=P. In the row case, if |P|≤56, subadditivity gives area(U)≤56T₀. Otherwise the long row has at least |P|/56 lattice steps. If some center has coordinate height d relative to this row (in units of the spacing between parallel lattice rows), the triangle on the row and that point has area at least δ|P|·|d|/112. Hence |d|≤112 and P occupies at most 225 rows. For each row the union of translates has area≤T₀: every triple of its translates has collinear choices, and Sas applies. To avoid any measurability assumption on separate subunions, apply this same argument to their closed convex hulls; separate affinity bounds all determinants in such a hull by two. Summing their areas gives area(U)≤225T₀<1100.

In the parallelogram case, |P|≤60(m+1)(n+1)≤135mn. If δmn>2, the full-array argument for this Q gives V≤1/(mn), so area(U)≤135. If δmn≤2, Pick gives area(H)≤270. Set B=cl conv K. For any planar convex body J, any two of its chords have absolute determinant at most 4 area(J): with the first chord as base, each endpoint of the other determines a triangle of area at most area(J); subtract the two signed double areas. The mixed determinant of a P-center chord and a K-chord is bounded by two. Bilinear expansion therefore bounds every pair of U-chords by

    4 area(H)+4+4 area(B) ≤ 1084+4T₀ < 1100.

Finally, the area of any bounded planar set is at most the maximal absolute determinant D of two chords in its compact closure. If D>0 choose two maximizing chords as a coordinate basis; by the Cramer determinant formulas all differences have both coordinate magnitudes ≤1, so the set fits in a coordinate unit rectangle of physical area D. If D=0 the set is collinear. This completes the proof. The value 1100 is an explicit upper bound, with no claim of optimality.

If P is a union of h lattice-convex subfamilies (the lattice may change from one to the next), the same proof gives area(U)≤1100h under avoidance. The proof of the 1100 bound in fact bounds outer area when a subunion might fail to be measurable: its final alternatives cover it by finitely many convex bodies, or by one coordinate rectangle. Therefore subadditivity is legitimate for the full measurable union.

### Improved constant 279

The threshold 1100 above can be replaced by 279. In the long-row case take the extreme occupied heights on *both* sides of the long row. The two triangles on the same base have disjoint interiors and fit in H. If the row span is s and the base length in lattice steps is m, Pick gives δms/2≤area(H)≤δ|P|. For |P|>56 we have m≥|P|/56, so s≤112: there are at most 113 rows in total and area(U)≤113T₀<274.

In the last parallelogram case area(H)≤270, put B=cl conv K and take chords v,w of B maximizing D=|det(v,w)|. As above, B fits in a translate of [0,v]+[0,w]. Also D≤2area(B): on the base v take one triangular apex at each extreme height of B perpendicular to v. The two triangles have disjoint interiors and their total area is half the base length times the full perpendicular width, hence at least D/2. For any convex compact L and vector v, Cavalieri's principle on lines parallel to v gives area(L+[0,v])=area(L)+sup_{x,y∈L}|det(v,x−y)|. Apply this first to H and v, then to H+[0,v] and w. The first increment is at most two by mixed chord duality and convexification. The second is at most 2+D. Consequently

    area(U)≤area(H+B)≤270+4+D≤274+2T₀<279.

All other cases above already have area below 279. In particular the h-subfamily version improves to 279h.

[Integer near-determinant reduction and formal sources](formal/README.md) · [Lattice parallelograms and convex subsets](LatticeParallelograms.md)

The exact values of Koizumi’s Euclidean lattice maximum for N=27 through 44 are in the [finite search package](portable-koizumi/README.md). It includes extremal configurations and independent exhaustive verifiers. [Historical context](RelatedWork.md)

For the Euclidean lattice model, f(N)/N is at most the continuum area supremum C for every N and converges to C, allowing C=∞. Open unit squares around lattice sites give the upper transfer, and the lattice cells meeting a compact avoiding set give the reverse limit. [Constant-preserving transfer](KoizumiSharpTransfer.md)

Four translates of any connected measurable shape satisfy the sharp area threshold 4π/(3√3). Seven translates of a parallelogram and eight translates of a triangle also satisfy this bound. The arguments use common convex subsets and extend to unions with arbitrarily many pieces containing sufficiently large copies of the same core. [Four arbitrary translates](CommonConvexBody.md) · [Parallelogram case](CommonParallelogram.md) · [Triangle case](CommonTriangle.md)

For the Euclidean lattice question, the entire equality of limiting constants now has a standalone Lean proof, including recovery of the continuum supremum by sampling compact sets and attainment of the finite lattice maxima. A second locally checked project reduction shows that a uniform bound along arbitrarily large integer scales suffices. The single remaining hypothesis concerns finite boxes. [Complete Lean proof and explanatory note](euclidean-limit/README.md) · [Cofinal finite-box reduction](formal/reductions/mo-218508.R1.H1.R3.lean)

The written estimates also give a comparison across integer scales and a deficit of order √N for up to three sign classes. Additional geometric results cover large common polygonal cores, four-piece sign patterns and connected ranges of lattice projection levels. [Finite deficit](euclidean-limit/FiniteDeficit.md) · [Scale comparison](euclidean-limit/ScaleComparison.md) · [Polygonal cores](CommonPolytopes.md) · [Four-piece patterns](FourPiecePatterns.md) · [Projection levels](KoizumiProjectionRuns.md)

The written proofs determine the second-order square-root term and the limiting disk for optimal small-triangle configurations. They also give a strict uniform gap for the three-body large-triangle case and eventual equality of the first three restricted lattice maxima. [Statements, proofs and block construction](structure/README.md)

Two finite configuration searches classify the maximizers for scales 27 through 44 up to lattice isometry. The exact point coordinates and checking programs are available. [Finite maximizers](finite-maximizers/README.md) · [Four connected translates](structure/FourTranslateLattice.md)

The accompanying Lean modules include the exact integer row bound and the cofinal threshold equivalence. [Sources and module information](structure/LeanModules.txt)
