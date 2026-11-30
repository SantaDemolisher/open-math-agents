# Which seven-term supports attain square weight 17?

For a nonzero polynomial with nonnegative integer coefficients, let W be the sum of the binary digit weights of its coefficients. Among polynomials with exactly seven nonzero terms the sharp lower bound is W(P²) ≥ 17. Up to translation, reflection, and positive dilation of the support, precisely four supports attain equality.

| Support | Coefficients in increasing degree order |
| --- | --- |
| 0,1,2,3,4,5,6 | 1,1,2,2,4,2,4 |
| 0,1,2,3,4,5,7 | 1,2,2,1,2,2,2 |
| 0,1,2,3,4,6,8 | 1,2,2,2,2,2,2 |
| 0,1,2,3,5,6,8 | 1,2,2,4,8,8,16 |

For each row, direct convolution gives weight 17. Translation and dilation move the coefficients of the square to distinct translated or dilated degrees. Reflection reverses their order. These transformations preserve weight.

Write S for the support. Each element of S+S carries a positive coefficient, so equality implies |S+S| ≤ 17. The collision argument in PrefixCertificate.md works directly with seven marks and eighteen candidate pair sums: a node with more than seventeen different formal sums must identify a pair among eighteen chosen representatives. Intersect with each feasible collision hyperplane and continue to larger rank. Every feasible terminal with at most seventeen formal sums has a one-dimensional solution space after removing translation, and its primitive ray has a unit gap. This gives integral dilation. The exact calculation has 375 feasible nodes, 1,353 feasible pair-collision edges and 82 oriented terminal rays. Reflection leaves 44 support patterns. The alternative cyclic-group proof in SevenAndEightShapeProof.md yields the same finite list by direct enumeration.

Write each input coefficient in the form 2ᵛᵢuᵢ with uᵢ odd. The valuation of the unordered contribution at positions i and j is vᵢ+vⱼ+[i≠j]. In any slot with multiple positive contributions whose sum is a power of two, the minimum valuation occurs a positive even number of times. Subtracting an affine function of the marks from the valuations preserves all comparisons within each slot. Every candidate has two neighboring marks differing by one, so both valuations at such a pair may be set to zero with an integer affine function.

If the sumset has m elements, at most 17−m of its slots can have weight greater than one. For each support outside the four displayed rows, enumerate all supersets E of size 17−m of the exceptional multiple slots, allowing single slots to be exceptional in the original polynomial. On all multiple slots outside E enumerate the possible sets of minima of even cardinality. Equalities among their affine valuation expressions are eliminated over the rationals; the strict inequalities and integrality of the resulting valuations are then checked. The replay retains any branch with more than one free parameter without drawing a conclusion, so elimination of a support is conservative. None of these unresolved branches occurs for the 40 supports outside the displayed list.

Only two pairs (S,E) survive. In either pair m=15 and E is the unique surviving two-element superset. There are more than two multiple slots: if the actual exceptional multiple-slot set were smaller, another two-element superset would also survive. Thus the two specified degrees each have weight exactly two, and every other slot, including all singleton slots, has weight one. A singleton pure product forces both of its odd factors to equal one.

* For S=(0,1,2,3,4,5,8), E={6,8}. The normalized valuations at the seven marks are (0,0,−1,−1,−3,−3,−6). The singleton products force every odd part except u₂ to equal one. At degree 8, the pairings of indices are (0,6), (3,5), and (4,4). Their odd parts are all one; after removal of their common dyadic scale, their contributions are 2, 8, and 1. Their sum 11 has weight three.

* For S=(0,1,2,3,4,6,7), E={2,5}. The normalized valuations are (0,0,a,a,a,2a−1,2a−1), with integral a≥2. Singleton products give u₀=u₁=u₄=u₅=u₆=1. Set U=u₂ and V=u₃. The degree-2 coefficient, after dyadic rescaling, is 1+2ᵃ⁺¹U; weight two forces U=1. At degree 5 the rescaled coefficient is 1+2ᵃUV, so V=1. At degree 8 the pairings are (1,6), (2,5), and (4,4), giving 2²ᵃ+2³ᵃ+2²ᵃ. Its two powers after addition have exponents 2a+1 and 3a. They are distinct since a≥2, contradicting purity at degree 8.

Run `python3 equality_four.py` with equality_dag.py, sharp_shape_arrangement.py, and seven_standard.py in the same directory. This verifies the four witnesses, enumerates the shapes and valuation laws, checks the singleton constraints and final degree pairings, and verifies the numerical obstruction in the first residual case. The final two binary-weight deductions for the second residual are given above.

## The two sparse cases also determine the coefficients

For the last two rows of the table, every attaining polynomial has precisely the displayed coefficients up to a common dyadic factor and an affine change of their dyadic exponents. With the support normalized as in the table, this means that a coefficient at degree i is multiplied by 2^(b+ci), with integers b,c chosen so that the resulting exponents are nonnegative. Such a change multiplies every contribution at square degree j by the same factor 2^(2b+cj) and preserves its digit weight.

For support (0,1,2,3,4,6,8), the unique possible exceptional set is {3,12}, and the relative valuations are (0,0,−1,−2,−3,−5,−7). The singleton products force every odd part except u₂ and u₄ to be one. At degrees 3 and 12 the respective rescaled coefficients are 1+2u₂ and 1+2u₄. Both must have weight two, so u₂=u₄=1.

For support (0,1,2,3,5,6,8), the unique possible exceptional set is {4}, and the relative valuations are (0,0,−1,−1,−2,−3,−4). Only u₂ and u₃ may have nontrivial odd parts. At degree 4 the rescaled coefficient is u₂²+4u₃, congruent to 5 modulo 8. Its two low set bits already use its entire weight budget of two, so the coefficient is exactly 5. Positivity now forces u₂=u₃=1.

The additional replay is `python3 equality_two_rigid.py`.

## Rigidity on support (0,1,2,3,4,5,7)

On this support the sumset has 14 elements, so the total extra weight above one per slot is three. The direct minimum-tie enumeration for zero, one, two, or three exceptional multiple slots has exactly nine surviving patterns, all with three exceptional slots. Each exceptional slot therefore has weight two and all others have weight one. Singleton products force every odd part except U=u₂ and V=u₃ to be one.

Six patterns have fixed relative valuations. The following table gives the necessary rescaled coefficients used to settle them. A pure positive coefficient is a power of two.

| Exceptional degrees | Consequence |
| --- | --- |
| 2,5,7 | Degree 5 has coefficient 3+4UV. Its two low bits and at least one higher bit exceed weight two. |
| 2,5,8 | Degree 8 gives 5+8V. Its two low bits and at least one higher bit exceed weight two. |
| 2,5,10 | Degrees 2 and 10 give 1+4U and 1+4V, forcing U=V=1. Degree 6 then gives 1+4U+V²=6, contradicting purity. |
| 3,4,6 | Pure degrees 8 and 10 give V+3 and V+1. The only two positive powers of two differing by two are 4 and 2, so V=1. Pure degrees 2 and 5 then give U+1 and U+3, forcing U=1. |
| 4,7,8 | Degree 4 gives 2+4V+U², congruent to 7 modulo 8, exceeding weight two. |
| 5,6,8 | Pure degree 4 gives 1+4V+U², congruent to 6 modulo 8. |

The three other patterns have an integer parameter k.

* For exceptional degrees 2,3,6, with k≥2, pure degrees 8 and 10 give 2ᵏ+V+1 and V+1. They are both powers of two, so V+1=2ᵏ. Degree 3 gives V+2ᵏ⁺¹U. Its two terms have disjoint binary supports, with total weight at least k+1≥3.
* For exceptional degrees 2,3,8, with k≥2, pure degree 4 gives 1+2ᵏ⁺¹V+U². It is greater than two and congruent to two modulo eight.
* For exceptional degrees 3,6,10, with k≥4, pure degree 8 gives V+3. Since it is a power of two at least four, V+1 is congruent to two modulo four. Pure degree 7 gives V+1+2ᵏ⁻²U, which is greater than two and congruent to two modulo four.

Thus only degrees 3,4,6 can be exceptional. The determining valuation vector is (0,0,−1,−3,−3,−4,−6), with all odd parts one. The second table row at the start of the note represents this unique coefficient profile up to affine dyadic rescaling. Together with the preceding two cases, this proves coefficient rigidity for every nonprogression support attaining 17. Run `python3 equality_hole_rigid.py` to check each listed relative valuation and coefficient expression.

## Classification when all coefficients are powers of two

The four rows in the table also classify *every* seven-term minimizer with dyadic coefficients, up to the stated equivalences. Only the progression case requires an additional argument.

For progression indices 0 through 6 let vᵢ denote the coefficient exponents. Fix v₀=v₁=0 by subtracting an affine function of degree. At a square degree d start with the affine forms vᵢ+vⱼ+[i≠j], one per unordered pair i+j=d. Within a fixed rational affine parameter space, equal forms represent two identical powers of two. Replace any equal pair e,e by e+1, repeating to termination. This gives a finite list of distinct forms at each degree. If no two remaining forms at the same degree coincide at an integer specialization, the sum of the list lengths is exactly the weight.

To account for every specialization, branch on each possible equality of two distinct forms at the same degree. Substituting such a nonconstant affine equality lowers the dimension, so this recursion terminates. If all differences in a slot are constant, its current contribution cannot decrease at any descendant. Every other occupied slot still contributes at least one. Their sum is a valid lower bound for pruning a branch that cannot reach 17. A zero-dimensional point with a nonintegral valuation has no integral specialization.

The exact enumeration visits 6,075 distinct affine parameter spaces. No positive-dimensional space has residual weight at most 17. The only integral zero-dimensional possibilities are (0,0,1,1,2,1,2) and (0,0,2,2,3,3,4). Reversing the first vector and renormalizing its first two entries gives the second. The first table row gives the attaining coefficients. Run `python3 equality_dyadic_ap.py` to check this enumeration.

The classification for arbitrary positive coefficients leaves one question: can an arithmetic-progression support attain 17 when some odd part exceeds one?
