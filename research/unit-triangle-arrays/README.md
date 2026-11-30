# Unit-area triangles in full parallelogram arrays of connected translates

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
