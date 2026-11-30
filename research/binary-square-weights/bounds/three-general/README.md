# Three runs at every weight

For each positive k, only finitely many odd integers with exactly three runs of binary ones have w(n²)=w(n)=k. Their binary lengths are less than 6k. This holds even at weights admitting infinitely many unrestricted odd solutions. The program three_counts.py enumerates every such integer at any specified weight. The table gives counts and maxima at weights 3 through 45. At weight 15 there are 235 three-run solutions although the unrestricted set is infinite.

## Separation estimate

Put M(t)=2^t−1. For any positive a,b,c,g set X=M(a)+2^(a+g)M(b). Then

    w(X²) + w(X M(c)) ≥ a+b+2.

Equality occurs at (a,b,g,c)=(3,1,1,2). To prove the estimate, expand X as four signed powers of two and M(c) as two. In X² replace each off-diagonal factor of two by a shift. Both X² and X M(c) have constant term +1. Starting with that term, process terms in increasing exponent, breaking ties by index. For a signed carry t and a gap d, the low d bits have weight w(t mod 2^d) and the new carry is floor(t/2^d) plus the next signed term. When 2^d exceeds t≥0 the low weight is w(t). When it exceeds −1−t for t<0 the low weight is d−w(−1−t). Thus only finitely many order and small-gap decisions occur and the final weight is affine on each resulting integer region. The exact libisl computation in three_global.py starts with all positive a,b,c,g, partitions into 15 regions for the square and 136 joint regions for the two expressions, and verifies that the intersection of each with failure of the estimate is empty. The machine-readable table contains all resulting regions and affine weights. Run python3 -B three_global.py with libisl installed to regenerate it. This is a computer-assisted proof over unbounded integer variables.

## Bound on binary length

Write n=A+2^p B+2^(p+g) C, where A=M(a), B=M(b), C=M(c), and p>a, g>b. Let L be the maximum binary length of A², 2AB, 2AC, B², 2BC and C². All run widths are at most k−2, so L≤2k−3. If both p and g exceed L, only the terms starting at 2p and p+g can overlap. Even their sum ends below the start of the next term, since adding two terms extends the upper end by at most one bit. The other four terms contribute a+max(a,b)+max(b,c)+c ≥ k; the central sum is positive. Here w(M(u)M(v))=max(u,v), as follows by splitting the product at the larger exponent. Thus some short gap is necessary.

If p≤L, group the first two terms as X=A+2^p B and put h=p+g. Once h reaches the larger of the binary lengths of X² and 2XC, the three blocks in n² separate. Their total weight is at least a+b+2+c by the estimate above. Otherwise the binary length h+c is strictly below max(2p+2b+c,p+b+2c+1), hence below 6k. If g≤L use Y=B+2^g C instead. Once p reaches the larger of the binary lengths of A² and 2AY, separation gives excess at least two by the same estimate with the two-run factor Y. Otherwise the length p+g+c is below max(2a+g+c,a+2g+2c+1), again below 6k. The enumerator covers p≤L first and then handles g≤L with p>L, so each integer occurs exactly once.

The table can be regenerated with python3 three_counts.py 45. Each record includes the greatest number, its binary length, and its parameters (a,b,c,p,p+g). A zero maximum indicates an empty set.

## Exact largest member and complete classification

For every k≥6, the largest three-run solution has binary length 3k−7. Put t=k−3 and B=2^t. The largest member is 2B³+2B²−B+1. Its three runs, from low to high, have widths (1,k−2,1) and start exponents (0,k−3,3k−8). At k=5 the largest is 279. At k≤4 there are no three-run solutions.

For the witness, its square is 4B⁶+8B⁵+4B²+(B−2)B+1. These blocks are disjoint for t≥3, and B−2 has t−1 binary ones. The square therefore has weight t+3=k.

For maximality and the full classification, use variables (a,b,c,x,y) for the three positive run widths and the lengths of the two intervening positive zero gaps. Expand the number into six signed powers at successive run endpoints, then expand its square into 21 signed terms, with each off-diagonal exponent increased by one. The ordered-carry computation described above applies unchanged. The pair of endpoint indices orders terms componentwise. Increasing one or both indices increases the endpoint sum by at least one, whereas the diagonal offset can decrease by at most one. Consequently each minimal unprocessed term is among the minimal index pairs, with ties resolved by the original index. Branch over those choices and all gap intervals, stopping a branch as soon as already emitted bits exceed the target. Those low bits cannot be changed by subsequent terms. The unrestricted calculation makes 41,189 recursive visits and leaves 1,518 disjoint equality regions.

The complete regions are in three-all-cells.json. For k≥6, a number larger than the displayed witness either has x+y>2k−7 or has x+y=2k−7 and a higher leading run (c>1) or an earlier next one (c=1 and y<k−3). When both c and y agree with the witness, its middle run already has the greatest possible width k−2. The program validate_three.py intersects every unrestricted equality region with the larger-number inequalities and finds each intersection empty. It also counts the integer points in every fixed-weight slice from 3 through 45 and obtains exactly the separate direct-enumeration counts. Run python3 -B three_max.py all followed by python3 -B validate_three.py. The optional three_max.py maximum command provides a second, shorter maximality check using the separation estimate.
