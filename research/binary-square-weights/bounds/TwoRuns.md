# Classification of odd equal-weight squares with exactly two runs of ones

Let the binary digits of n, read from the high end, consist of b ones, g zeros, and a ones, where a,b,g are positive. Write w for the number of binary ones. Then w(n²)=w(n)=a+b holds exactly in the following three disjoint cases.

| Case | Conditions |
| --- | --- |
| I | b < g < a−b |
| II | a=2g, a≤b, and 2b≤3a−4 |
| III | b=2g, 4≤b<a, and 2a≤3b |

This classifies all such odd integers for every input weight and every length. At a fixed weight k≥2, put t=⌊(k−2)/3⌋. Case I gives t(k−1)−3t(t+1)/2 numbers. Case II gives one for each integer g in [⌈(k+2)/5⌉,⌊k/4⌋]. Case III gives one for each g in [max(2,⌈k/5⌉),⌊(k−1)/4⌋]. The count of an empty interval is zero. For k≥5 the unique largest example is 2^(2k−4)+2^(k−1)−1. For k=14 the count is 23 and the largest is 16,785,407. We make no priority claim for the classification.

To obtain the classification, expand n² with n=2^(a+b+g)−2^(a+g)+2^a−1. Label the ten unordered pairs of endpoints in that square. A cross term contributes its sign at an exponent one above the sum of the endpoint exponents. The four diagonal terms have positive sign. Each exponent is an affine function of (a,b,g).

Sort terms by increasing exponent, breaking ties by their original indices. At any position let c be the signed carry including the current term, and let d be the distance to the next term. The next d output bits represent c modulo 2^d. The signed carry into the next term is ⌊c/2^d⌋. This identity also applies when d=0. Once 2^d exceeds a positive c, its contribution is w(c) and it leaves zero carry. For c<0, as soon as 2^d>−1−c the contribution is d−w(−1−c), since the low d digits are the complement of those of −1−c, and the carry is −1. These rules make the output weight affine in (a,b,g) on each branch.

The exact program two_run_polyhedra.py intersects the order and gap conditions as integer linear inequalities, starting from all positive triples. It branches on every possible next label and every gap below its carry threshold, and uses one branch for the infinite tail. It discards only empty sets of integer triples (libisl). There are fifteen feasible terminal branches. Intersecting each with output weight a+b and taking their union gives exactly I, II and III. The program verifies both set differences against those three displayed regions. To replay, run python3 two_run_polyhedra.py with libisl installed; set ISL_LIBRARY to its shared-library path if needed. The inequalities are symbolic and cover unbounded parameters.

For the fixed-weight count substitute a=k−b in I to get k−3b−1 allowed gaps for each b=1,…,t. In II use b=k−2g, and in III use a=k−2g. At k≥5 the largest gap is k−3, attained uniquely with b=1 and a=k−1 in case I. The other two cases give g≤k/4. Binary length equals k+g, which proves the maximum formula.
