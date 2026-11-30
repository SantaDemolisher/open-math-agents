# The weights admitting infinitely many four-run solutions

There are infinitely many odd integers with exactly four binary runs of ones and w(n)=w(n²)=k precisely when k=12, k=16, or k≥18. Infinitely many with at most three runs are impossible at every fixed weight. In particular at weights 13 and 17, exactly five runs are necessary and sufficient for an infinite family.

### Constructing the infinite cases

For positive a,b put R(a,b)=2^(a+b+1)−2^a−1. In binary it has a low ones and b high ones separated by one zero. Take X=R(a,b) and Y=R(g,c). For every sufficiently large h, n=X+2^h Y has four runs and w(n)=a+b+g+c. Its square weight is w(X²)+w(XY)+w(Y²) by disjointness of the three square blocks. The exact signed-carry algorithm computes all affine weight laws for these three expressions jointly. It partitions the full positive four-dimensional parameter set into 258 regions. Intersecting with weight equality leaves 50 regions; projecting their integer points onto k gives exactly {12,16}∪{k≥18}. The code verifies both set differences for this projection. Run python3 -B four_one_gap.py with libisl installed.

Among the explicit witnesses, b=3 with (g,c)=(a+4,a+2) or (a+5,a+3) works for every a≥6. The respective weights are 3a+9 and 3a+11. Taking b=4 with (g,c)=(a+7,a+5) works for a≥7, giving weight 3a+16. Thus three simple families already supply every sufficiently large weight. The equality cells give the remaining small witnesses.

### Excluding every four-run family at the other weights

For k<4 there cannot be four positive run widths. For k=4,…,11,13,14,15,17 use the finite-window theorem for any fixed four widths in RunCountBound.md. With M(u)=2^u−1 and H the binary length of the square of the sum of the four M(u), a family is infinite if and only if it has a witness with highest start h in (12H,12H+12]. The direct program exhausts every legal exponent tuple in this window with integer arithmetic. None has square weight k for any of the listed weights. There are 77,592,274 tuples at weight 15 and 150,939,224 at weight 17. Compile direct_window.cpp with a C++17 compiler and run once with each listed k. Each line of standard output would give one witness; the counts go to standard error. The full transcript is in four-direct.txt. An independent search pruning by invariant low bits gave the same answers.

For k=13 the factors 23 and 1471 furnish a five-run family. At k=17 the factors 479 and 1471 do the same: their input weights are 8 and 9, their square weights are both 5 and the product has weight 7. Shifting the second factor sufficiently far separates the three square blocks. The lower bound five follows from the four-run exclusion and the finiteness for three or fewer runs.

Hare, Laishram and Stoll established unrestricted infinitude at k=12,13 and k≥16, including the examples using (111,111), (23,1471) and (111,1919). Our classification concerns the prescribed run count. [Aloui et al., introduction and references](https://arxiv.org/abs/2203.05451).
