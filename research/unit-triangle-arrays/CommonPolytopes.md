# Common parallelogram and triangle cores in planar unit-area avoidance

Let T₀=4π/(3√3). Suppose a measurable planar set U is a union of connected sets and contains no unit-area triangle. Then area(U)≤T₀ under either hypothesis below.

- Every piece contains a translate of one open parallelogram of area V>6−4√2.
- Every piece contains a translate of one open triangle of area V>1−1/√2.

Consequently an avoiding union of at most seven translates of one parallelogram or at most eight translates of one triangle has area ≤T₀. Translates may overlap. The disk with supremal triangle area one gives equality in the common-core upper bound, because its open interior contains sufficiently large cores of both types. Optimal constants within the fixed finite polygon-translate subfamilies are not identified here.

### Reducing the problem to three marked cores

A triangle with two vertices in the same connected piece is smaller than one: the continuous unsigned area image of the corresponding product is connected, includes zero, and omits one. Thus a closed-core triangle with two vertices in one core, as a limit, has doubled area at most 2.

Mark one core in each piece. It suffices to find a subunit-area triangle in each product of three marked cores. Connectedness then makes every triangle in the corresponding product of original pieces subunit. For each compact subset H⊆U, separate affinity of the signed area shows that the largest triangle area in conv(H) equals that in H. Sas's theorem therefore gives area(H)≤T₀ and inner regularity yields area(U)≤T₀. [Sas, *Über eine Extremumeigenschaft der Ellipsen*](https://www.numdam.org/item/CM_1939__6__468_0/)

### Parallelograms

An area-preserving affine transformation makes the common parallelogram a square of side s=√V. For the difference u of two marked centers, use a full diagonal of the first square as base and a corner of the other as apex. Choosing the diagonal sign and the apex corner gives doubled area s‖u‖₁+V. Hence s‖u‖₁≤2−V, in particular V≤2 even with just a single core.

Consider three centers with absolute doubled area t. Their x+y and x−y spans are each at most (2−V)/s. A triangle within a rectangle has doubled area at most the rectangle's area; the coordinate transformation has determinant of magnitude 2. Thus t≤(2−V)²/(2V).

If t<2 the centers suffice. Otherwise t≥2≥V and order the centers with positive orientation. Write w,h for their ordinary coordinate spans. Move each center to the square corner minimizing its linear contribution to the signed doubled area change. The linear parts are determinants of the individual displacements with the corresponding opposite sides. Their sum is −s(w+h) because the total variation of three cyclic coordinates equals twice their span. The quadratic part is the signed doubled area of three offsets within one square, so it is at most V. Since t≤wh the resulting signed doubled area is at most
```
t−s(w+h)+V ≤ (√t−√V)².
```
For t≥V the last bound is increasing, and
```
0 ≤ √t−√V ≤ (2−V)/√(2V)−√V < √2
```
by V>(2−√2)². The corner triangle therefore has signed doubled area below 2. By moving continuously from the center triple toward it, one reaches signed doubled area strictly between −2 and 2, with points inside the open cores. The preceding reduction applies. Seven translates with total area greater than T₀ would require V>T₀/7>6−4√2.

### Triangles

An area-preserving affine transformation makes the common triangle x>0,y>0,x+y<s, with s²=2V. Use its translation vectors as marked representatives. For a difference u put g(u)=s max(|u₁|,|u₂|,|u₁+u₂|), the largest |det(l,u)| over the three template edges l. Choose a maximizing full edge as the base in one core and the opposite template vertex in the other. By swapping which core supplies the edge, the two signed doubled areas have the form b±det(l,u) with |b|=2V. Thus
```
g(u)≤M=2−2V.
```
In particular V≤1. For a triple of translation vectors let t be its absolute doubled area and m the greatest g on its three sides. Their coordinate spans are at most m/s, hence t≤m²/(2V) and m≤M.

If t<2 use the same interior offset in every marked core. Otherwise select the side attaining m, use one common offset in its two cores, and choose the apex offset independently in its own core. The signed doubled-area corrections fill [−m,m] in the closures because the template difference body is convex and symmetric and the chosen linear functional has extrema ±m. Since t≥2≥2V, the function t−√(2Vt) increases on the relevant range. Therefore
```
t−m ≤ M²/(2V)−M = 2/V−6+4V < 2
```
using 1−1/√2<V≤1. An absolute doubled area below 2 is attainable, including the case m≥t, and persists under approximation from the open cores. Eight translates with total area greater than T₀ would require V>T₀/8>1−1/√2.

Both proofs use pairwise and triple constraints alone and therefore apply with any number of pieces carrying the stated common core. Mauldin's general bound for up to three compact convex bodies is the earlier arbitrary-shape result. [Mauldin, Section 5](https://sites.math.unt.edu/~mauldin/papers/no153.pdf)
