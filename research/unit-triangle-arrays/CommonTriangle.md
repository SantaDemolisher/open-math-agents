# Common triangular cores

Let U be a measurable unit-triangle-avoiding union of connected pieces, each containing a translate of the same open triangle of area V>4−2√3. Then area(U)≤T₀=4π/(3√3). In particular any union of at most four translates of a triangle has the upper threshold T₀.

Apply an area-preserving affine change taking the common core to x>0, y>0, x+y<s, with s²=2V. Write p for the translation vector of each marked copy. For any difference u between two such vectors and x,y in the common core, the triangle with vertices p+x, p+y, p+u+x uses two points of one connected piece; it has area less than one by interpolation to a repeated vertex. Supremizing gives
```
s max(|u₁|,|u₂|,|u₁+u₂|) ≤ 2,
```
by taking the determinant extrema at the three corners. Put D=2/s. For any three translation vectors pᵢ their coordinate ranges have length at most D and therefore their doubled area is at most D²=2/V.

Choose M₁=maxᵢ pᵢ₁, M₂=maxᵢ pᵢ₂ and o=(M₁,M₂). Each vector o−pᵢ has nonnegative coordinates and coordinate sum at most 2D. For λ=min(1,s/(2D))=min(1,V/2), the contracted point pᵢ+λ(o−pᵢ) belongs to the closure of its core. The contracted triangle has doubled area at most 2(1−λ)²/V<2 when V>4−2√3. Approximating the three selected points from within the open triangles preserves the strict inequality. By connectedness every triangle from the same product of original pieces has area below one. The convex-hull and Sas argument gives area(U)≤T₀. If the union of at most four translates of the triangle has area greater than T₀ then V>T₀/4>4−2√3, as required. [Sas (1939)](https://www.numdam.org/item/CM_1939__6__468_0/)

Here the four-translate restriction concerns the number of translates; the triangular core statement permits arbitrarily many pieces of varying shape.

The sufficient core threshold improves to V>1/2 by moving just one triangle vertex. For a triple of marked translation vectors let t be its absolute doubled area and m the largest value of s·max(|u₁|,|u₂|,|u₁+u₂|) over its three differences. We know m≤2. Since both coordinate ranges are at most m/s, t≤(m/s)² and hence m≥s√t; also t≤2/V. Leave two of the three core offsets equal and vary the third. In the closures the corrections to the signed doubled area fill [−m,m] when the fixed pair is the side attaining m, by the definition and symmetry of the difference body of the triangle. The smallest attainable absolute doubled area is at most max(0,t−m). If t≥m, then t≥s² and t−s√t is increasing on this range. Consequently
```
t−m ≤ 2/V−s√(2/V)=2/V−2<2
```
when V>1/2. The same approximation and interpolation finish. This estimate also applies to a common parallelogram since its corresponding maximal-triangle estimate is t≤m²/(2V).

## Eight translates with the full two-triangle constraint

The sufficient strict core area further improves to **V>1−1/√2≈0.292893**. Since T₀/8≈0.30230, every avoiding union of at most eight translates of one triangle has area at most T₀.

For any center difference u, use as base the full edge l of one triangular core which maximizes |det(l,u)|=g(u)=s max(|u₁|,|u₂|,|u₁+u₂|). Use the opposite triangle vertex as the apex offset in the other translated core. Both choices of which core supplies the edge are permitted. Their signed doubled areas have the form b±det(l,u), where |b|=2V is the doubled area of the single template. At least one has magnitude 2V+g(u). All such closed-corner triangles are limits of triangles below unit area, hence g(u)≤2−2V. In particular V≤1.

Put M=2−2V. With t the center triangle's doubled area and m its largest g-value, the preceding one-vertex argument gives m≤M and t≤m²/(2V). If t<2, use a common interior core offset in all three copies. Otherwise t≥2≥2V and t−√(2Vt) increases with t, so its largest possible value is
```
M²/(2V)−M = 2/V−6+4V < 2
```
for 1−1/√2<V≤1. The closed-corner correction interval [−m,m] produces a triangle of doubled area strictly below 2, which can be approximated from inside the open cores. Connectedness and Sas finish as before.

For the broader common-core theorem the constant T₀ is sharp: a critical open disk contains a triangle of area arbitrarily close to 1 and a parallelogram of area arbitrarily close to twice the squared disk radius, enough for either core assumption. Sharpness within the restricted finite-translate family is a different question. In fact the preceding argument gives some positive gap below T₀ for that family. Otherwise take a sequence with areas tending to T₀. Eventually the core threshold applies, so every triangle in the convex hulls has area at most one. These hulls are polygons with a uniformly bounded number of vertices and areas tending to T₀ by Sas. Normalize a maximum-area triangle of each hull to a fixed reference triangle. Every normalized hull lies in the fixed anticomplementary triangle of the reference triangle, by maximality and the three signed barycentric coordinates. Extract a convergent subsequence of its finitely many vertices (pad lists by repetitions). The limit is a positive-area polygon with maximal-triangle-to-hull area ratio exactly 1/T₀, contradicting the equality characterization in Sas's theorem, which forces an ellipse. This argument does not provide a numerical gap.
