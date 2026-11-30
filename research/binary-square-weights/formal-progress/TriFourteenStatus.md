# Weight-14 trinomials

The two mathematical replays are ThreePureEndpoint.md and TriHeavyCompact.md. The latter is a new proof of the both-heavy branch with standard-library replay tri_heavy_compact.py, covering all integer displacement values and eliminating the unbounded four-bit split. TriEqualThree.md and tri_equal_three.py give the mixed-slot argument for both endpoint odd parts equal to 3.

The main Lean declarations with completed kernel checks include the following. All are under A261593ThreeFourteen except the named dense-byte theorem.

* three_support_forces_ap — the support exponents must be 0, s, 2s.
* three_support_pure_reduction — either endpoint of binary weight one forces an opposite odd root in the five low-square profiles.
* pure_product_three_or_more and pure_middle_heavy — the two nontrivial lower bounds in the pure-endpoint arithmetic budget.
* A261593ThreeSquare.dense_byte — exact terminal conditions when the low byte exceeds 23 and contains at least three set bits.
* sparse_square_gap_inverse — a separated two-bit square tail forces a lower bound on the binary weight of its suffix via an inverse residue.
* low_two_bit_pair — the explicit four complementary pairs when the factors have total weight twelve, product weight two and first square weight at most five.
* b_square_far and odd_square_factor_bound — for a ten-bit odd middle coefficient, the long-shift equation B²+9·2^k=1+2^r is impossible for k>0; the odd-factor bound is general.

The remaining both-heavy proof sources culminate in A261593FourteenTriFull.lean. Their proposed conclusion, ternary_polynomial_of_square_tables, makes the external low-square classification hypotheses explicit. Treat individual modules as verified only when their serial build log reports success and the final declaration has no sorryAx. The top-level declaration has not yet completed a kernel check.
