# Equal-weight-14 trinomials cannot have a power-of-two endpoint

Write w for the number of set bits, and W for the sum of w over coefficients of a polynomial. Let P have three positive coefficients at distinct exponents and W(P)=W(P²)=14. Both endpoint coefficients must have more than one bit.

Reflect so the first coefficient is a power of two, and call A=1,B,C the odd parts in positional order. If the positions are not an arithmetic progression, the three products from the first endpoint expose all input weights in distinct slots and the three other slots are positive. For arithmetic progressions the necessary equations are
w(B)+w(C)=13 and w(C)=w(BC)+w(C²)+M,
where M is the weight of the actual middle square coefficient. Equivalently M is one of f(B²,C,e) for an integer e, using the displacement function of the adjacent four-support proof. Neither B nor C can equal one.

Since w(BC)≥2 and M≥1, w(C)≥w(C²)+3. The unique weight-two odd square has root 3. The three-bit odd square roots are 2^h+1,7,23 and have input weight at most four. Consequently C has at least seven bits unless it is such an exceptional root, and none of these roots satisfies w(C)≥w(C²)+3. The published four-bit roots 13,15,47,111 have at most six bits, so w(C)≥8. As B is heavy, w(C)≤11. Aloui et al. Theorem 2 identifies the only five-bit-square roots at input weights 8 and 9 as 479 and 1471 respectively, and excludes them at 10 and 11. Its reported range for four-bit roots extends through 17 input bits, and for five-bit roots covers inputs of 4 to 15 bits. See [Aloui et al.](https://arxiv.org/pdf/2203.05451).

Any case with M=1 has B²+C=2^t. Hence t=w(C)+w(B²-1)≤w(C)+w(B)(w(B)+1)/2-1. The program enumerates all positive odd B with B²<2^t and computes C=2^t-B²; direct checks reject all 112 candidates.

* At w(C)=8, the inequalities require w(C²)=5, w(BC)=2, and M=1.
* At w(C)=9, w(C²)=6 forces M=1; w(C²)=5 forces C=1471 and w(BC)≤3. With fixed C a sparse product BC with two or three bits is enumerated by finite modular-inverse prefixes, as explained in FourSupport.md. Neither fixed exceptional square root gives a surviving product of the prescribed weight.
* At w(C)=10, w(C²)≥6 and w(BC)≤3. A three-bit product forces M=1. Otherwise w(B)=3, w(C)=10 and BC=1+2^t. Theorem 2.1 of Kaneko and Stoll yields BC<2^56. Test all 2≤t≤55 and all triples of binary bits of B below position t. One candidate satisfies the product and input conditions; its displacement possibilities all fail. See [Kaneko and Stoll](https://arxiv.org/pdf/2112.03077).
* At w(C)=11, w(C²)≥6 and w(BC)≤4. A four-bit product forces M=1. Otherwise B=1+2^h and w(BC)≤3 imply h≤11. Indeed if h>11 choose an empty residue class modulo h among the occupied bit positions of C and shift C so that the empty class is h-1. Base-2^h digits are then all below 2^(h-1), so multiplying by 1+2^h entails no carries across digit rows. One occupied row would contribute 22 bits to the product; two occupied adjacent rows would need all three output rows to be single-bit, forcing total input weight two. Nonadjacent rows or at least three rows give at least four output rows. Thus h≤11. Finite sparse-product enumeration at each h gives 31 candidates; the displacement weight checks reject all.

Replay with Python 3.10 or later and assertions enabled:

    python3 check_three.py

The checker uses only the standard library and its sibling check_ap.py. Its transcript is three-check.txt. Every displacement is covered: once either bit interval lies strictly above the other, the mixed weight is constant on the remaining infinite tail. This is a mathematical proof with finite computations, awaiting Lean verification.
