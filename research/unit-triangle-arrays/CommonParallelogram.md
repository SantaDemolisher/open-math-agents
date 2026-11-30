# Large common parallelograms in the unit-triangle problem

Write T₀=4π/(3√3). Suppose a measurable plane set U is a union of connected sets, each containing a translate of the same open parallelogram of area V≥4−2√3. If U contains no triangle of area one, then area(U)≤T₀. In particular any avoiding union of at most four translates of a single parallelogram has area at most T₀.

Apply a determinant-one affine change of coordinates so the common cores are open axis-parallel squares of side s=√V centered at the marked points. Let u be a difference of two such centers. Taking identical offsets x in the two squares and a second offset y in the first square gives an oriented doubled area det(u,y−x). Every triangle with two points in a connected piece has area less than one: its areas form a connected subset of the reals containing zero and omitting one. Taking the supremum over x and y therefore gives s(|u₁|+|u₂|)≤2.

For any three marked centers pᵢ use coordinates a=x+y,b=x−y. Both ranges have length at most 2/s. The smallest axis-parallel rectangle containing the three transformed centers has midpoint o′; its inverse o satisfies |pᵢ−o|₁≤1/s for all i. The transformed triangle has doubled area at most (2/s)² by coordinatewise affinity inside the enclosing rectangle. The original triangle consequently has doubled area at most 2/s².

Put λ=min(1,V/2). The three contracted points (1−λ)pᵢ+λo lie in the closures of their respective marked squares, since λ|pᵢ−o|∞≤λ/s≤s/2. Their doubled area is at most 2(1−λ)²/V≤2: for V≤2 the last inequality is equivalent to V²−8V+4≤0, whose smaller root is 4−2√3. They can be approximated by points inside those squares. If the last bound is strict, the original product of the three connected pieces therefore contains a triangle of area less than one, so every triangle in that product has area less than one. At equality, suppose the contracted triangle has area exactly one. Each displacement lies in the inscribed diamond of Manhattan radius s/2, so a displacement on the boundary of its square must be the midpoint of a side. A nondegenerate triangle cannot have all three sides axis-parallel. At a vertex opposite a side which is not axis-parallel, an interior displacement permits a small move decreasing the oriented area in magnitude; even at a side midpoint the two-way tangent along that square side permits such a move, since it is not parallel to the opposite triangle side. The three resulting points remain in the closed squares and produce an area strictly below one. Moving slightly toward their respective centers puts all three in the open squares and preserves the strict bound. This proves the claim at equality as well.

Under the stated core hypothesis every triple in U has area less than one. A compact subset K⊆U then has the same maximal triangle area as its convex hull, by maximizing the signed determinant separately at vertices of K. Sas's theorem gives area(K)≤T₀ and inner regularity gives area(U)≤T₀. For up to four parallelogram translates total area is at most 4V. If it exceeds T₀ then V>T₀/4>4−2√3, so the strict result suffices. [Sas's theorem](https://www.numdam.org/item/CM_1939__6__468_0/)

## Five translates

A contraction using the actual coordinate spans improves the sufficient strict core area to V>(21−3√33)/8. Consequently the same T₀ upper bound holds for any union of at most **five** translates of a parallelogram.

For three marked centers let w and h be their x and y spans. Their three Manhattan side lengths sum to 2(w+h), and each is at most 2/s. Thus w+h≤3/s. Contract the x coordinates about their midrange by the factor max(0,1−s/w), and the y coordinates independently by max(0,1−s/h), taking factor zero for zero span. Each coordinate moves by at most s/2. If either span is at most s, the resulting triangle has area zero. Otherwise the product of the two factors satisfies
```
(1−s/w)(1−s/h) = 1−s(w+h−s)/(wh)
                 ≤ 1−4s(w+h−s)/(w+h)²
                 = (1−2s/(w+h))² ≤ (1−2V/3)².
```
The second inequality uses w+h>2s. When both spans exceed s, necessarily V<3/2. Together with the original doubled-area bound 2/V, the new doubled area is at most 2(1−2V/3)²/V. This is strictly less than 2 when V>(21−3√33)/8, since the smaller root of 4V²−21V+9 is (21−3√33)/8. Approximate the contracted vertices by interior points and apply the previous connectedness and Sas argument. If a union of five parallelogram translates exceeded T₀ in total area, their common area V would exceed T₀/5≈0.48368, greater than the sufficient threshold ≈0.47079.

## Seven translates with the full two-square constraint

The sufficient strict core area improves to **V>6−4√2≈0.343146**. This is below T₀/7≈0.345486 and proves the T₀ upper threshold for all unions of at most seven translates of one parallelogram.

Use a full diagonal of one closed core as the base and a corner of another as apex. The base has midpoint at its center, and the largest absolute doubled area is s‖u‖₁+V after choosing the diagonal sign and the apex corner, where u is the center displacement. Each closed triangle is a limit of triangles using two points of one connected piece; their areas are less than one. Thus s‖u‖₁≤2−V. In particular V≤2. For a triple of centers the transformed coordinates x+y,x−y each have span at most (2−V)/s. The original absolute doubled area t is therefore at most (2−V)²/(2V).

If t<2, the centers themselves give the required small triangle. Otherwise t≥2≥V. Order the vertices so their signed doubled area is t. Move each to the corner of its square minimizing its own linear contribution to the doubled-area change. Writing w,h for the coordinate spans of the centers, the sum of the three minimal linear contributions is exactly −s(w+h), since each coordinate contributes s/2 times the variation of the opposite-side coordinate around the triangle. The remaining quadratic term is the signed doubled area of three offsets in a square of side s and is at most V. Since t≤wh, this corner choice gives signed doubled area at most
```
t−2√(Vt)+V = (√t−√V)².
```
The right hand side is increasing for t≥V. Its square root satisfies
```
√t−√V ≤ (2−V)/√(2V)−√V < √2
```
whenever V>(2−√2)²=6−4√2. If the chosen corner triangle has negative signed area of large magnitude, the straight interpolation from the center triple to the selected corner triple still crosses a signed area strictly between −2 and 2. By continuity the selected points can be taken inside the open cores. Thus each product of three connected pieces has a subunit triangle. The convex-hull and Sas argument gives the stated bound. Finally, area above T₀ for seven translates would force V>T₀/7.

For the broader common-core theorem the constant T₀ is sharp: a critical open disk contains a triangle of area arbitrarily close to 1 and a parallelogram of area arbitrarily close to twice the squared disk radius, enough for either core assumption. Sharpness within the restricted finite-translate family is a different question. In fact the preceding argument gives some positive gap below T₀ for that family. Otherwise take a sequence with areas tending to T₀. Eventually the core threshold applies, so every triangle in the convex hulls has area at most one. These hulls are polygons with a uniformly bounded number of vertices and areas tending to T₀ by Sas. Normalize a maximum-area triangle of each hull to a fixed reference triangle. Every normalized hull lies in the fixed anticomplementary triangle of the reference triangle, by maximality and the three signed barycentric coordinates. Extract a convergent subsequence of its finitely many vertices (pad lists by repetitions). The limit is a positive-area polygon with maximal-triangle-to-hull area ratio exactly 1/T₀, contradicting the equality characterization in Sas's theorem, which forces an ellipse. This argument does not provide a numerical gap.
