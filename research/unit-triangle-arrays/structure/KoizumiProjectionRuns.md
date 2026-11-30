# A uniform bound from gaps in one lattice projection

Let P be a finite N-avoiding lattice set in Koizumi's Euclidean sense. If consecutive occupied horizontal levels differ by at most 4, then |P|≤4(log 2)N. More generally if these levels have k runs separated by gaps greater than 4, then |P|≤4k(log 2)N. No condition is imposed on the number of gaps within each horizontal row.

Fix the leftmost and rightmost sites of an occupied row y, with integer distance w (possibly zero). For any other occupied level z choose one apex on that level. Its triangle with the two fixed endpoints has unsigned area w|z−y|/2. Consecutive occupied levels within the run change this area by at most 2w. An avoiding triple lies strictly below or above N after accounting for its diameter. Moving from below to above would require an increase strictly greater than the sum of the two diameters, at least 2w. Starting at level y, where the area is zero and w<N by repeated triples, every level consequently satisfies area+diameter<N.

For a single run let a,b be its least and greatest levels. Put H=max(y−a,b−y) and take an apex at the farther level. Its diameter is at least max(w,H). Therefore wH+2max(w,H)<2N. Integrality gives
```
(w+1)(H+1) = wH+w+H+1 ≤ wH+2max(w,H)+1 ≤ 2N.
```
At most w+1 sites are present in row y. Replace that row by an open rectangle of height 1 and width w+1. Its area covers the count, and distinct row rectangles do not overlap in height. At every height t within the row rectangle the distance to the farther end of (a−1/2,b+1/2) is at most H+1. Integrating the pointwise bound on section lengths gives
```
|P| ≤ ∫ from a−1/2 to b+1/2 of 2N / max(t−a+1/2,b+1/2−t) dt = 4(log 2)N.
```
For k runs apply this result to each run separately; passing to a subset preserves avoidance.

The identical coefficient works for the two diagonal lattice directions. Parametrize a primitive diagonal row along (1,1) or (1,−1), of length ℓ=√2. Row distance w in lattice steps means physical length wℓ; a separation H in integer projection levels means physical altitude H/ℓ. Thus area remains wH/2. To keep low and high branches separated, successive projection levels need differ by at most 4ℓ, equivalently by at most 5 integers. For a farthest-height apex, at least one endpoint has horizontal displacement at least wℓ/2, so its distance d satisfies 4d²≥w²ℓ²+4H²/ℓ²=2(w²+H²)≥(w+H)². It follows from wH+2d<2N that the integer wH+w+H≤2N−1. Apply the same integration in step units, using row rectangles of area w+1.

For any primitive fixed lattice direction of length ℓ≥1 the same argument gives |P|≤4k(log 2)(AN+1/2), where A=(ℓ+1/ℓ)/2 and consecutive integer projection levels in a run differ by at most 4ℓ. Indeed w≤d/ℓ and H≤ℓd, so wH+w+H≤wH+2Ad. To bound the extra unit in the rectangular count with full precision in this arbitrary direction, use wH+2d<2N, obtaining (w+1)(H+1)<2AN+1. The axial and diagonal bounds above have no additive correction. Any sequence with |P|/N unbounded must therefore have an unbounded number of long gaps in every fixed rational-direction projection. [Koizumi's original model](https://jkoizumi144.com/notes/erdos352.pdf)

The axial coefficient 4 log 2 is asymptotically optimal when the avoidance hypothesis involves only triples with a horizontal base. Take 0<y<1 and |x|<1/max(y,1−y). This domain has area 4 log 2, and every horizontal-base triangle in it has area below one. Approximate it from inside by a compact domain truncating y to [η,1−η] and shrinking the row widths by a factor 1−η. The horizontal triples in the compact domain have a uniform positive gap from area one, by compactness. In its √N dilation, all such lattice triples then satisfy A+d<N for large N. Every lattice row in the projected interval contains sites for all large N uniformly in the translation, since the minimum cross-sectional width grows as √N. Averaging a common lattice translation gives at least N times the compact-domain area many points. Let η decrease to zero. This sharpness statement concerns the horizontal-base condition; the original Koizumi model tests all triangles.
