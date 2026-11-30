# Odd squares with four or five binary ones

For odd positive n having **at most 9 maximal runs of ones**, w(n²)=4 if and only if n is 13, 15, 47 or 111. The input runs and gaps can be arbitrarily long. Consequently every counterexample to the conjecture of Bennett, Bugeaud and Mignotte must have at least 10 runs.

Under the same run bound the odd n with w(n²)=5 are exactly the three families 3+2^ℓ, 1+3·2^ℓ and 1+2^ℓ+2^(2ℓ−1) for ℓ≥3, together with 29, 31, 51, 79, 91, 95, 157, 223, 279, 479, 727, 1471 and 5793. This verifies Conjecture 3 of Aloui et al. on this subclass as well. Their Theorem 2 covers roots of bounded *input weight*; our restriction is on the number of runs, allowing unbounded input weight. [Aloui et al., Theorem 2 and Conjectures 2–3](https://arxiv.org/abs/2203.05451) · [Bennett, Bugeaud and Mignotte](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/perfect-powers-with-few-binary-digits-and-related-diophantine-problems-ii/FD5857A5AAA7FE34183F9CDB3A8DB2E9)

## Proof and exact replay

For r prescribed runs, read the binary word from the low end and let x₀,…,x₂ᵣ₋₂ be its successive positive run and gap lengths. With Eⱼ the sum of the first j lengths (E₀=0), the word represents n=Σⱼ(−1)^(j+1)2^Eⱼ for j=0,…,2r−1. Expand the square by unordered pairs. A diagonal contributes a positive power of two; an off-diagonal carries the product of the two signs at its exponent sum plus one. Process all signed terms in increasing exponent, handling ties by increasing index. The running carry t across d places contributes w(t mod 2^d) fixed low bits and leaves floor(t/2^d). For fixed t and sufficiently large d the weight is constant if t≥0 and is d−w(−1−t) if t<0. A finite split on the gap and the order therefore makes every contribution affine on an exact integer region. At the end, add the binary weight of the nonnegative final carry. The search omits no attainable ordering. Raising one endpoint index increases the raw endpoint sum by at least one, which covers any decrease in the off-diagonal adjustment. If that increase produces a tie, the smaller index pair precedes the larger.

The search stops whenever already settled digits exceed the target budget. Let L be the sum of all run and gap lengths, so n²≥2^(2L−2). Immediately before the next signed term at exponent e≤2L−2, at least one square bit remains at or above e. The implementation uses this extra bit only when that exponent inequality follows from xᵢ≥1 coefficient by coefficient. Every pruning operation is thus a lower bound on the final weight.

Each output JSON contains all remaining equality cells for every square weight 1 through 5. The second program translates the asserted finite roots and infinite families into run-length descriptions and verifies exact equality in both directions using integer set differences. All included numerical constants are also squared directly. Run with Python 3.10+ and libisl:

```
for r in $(seq 1 9); do python3 -B low_squares.py "$r" 5; done
python3 -B verify_low_squares.py 9
```

The proofs here are computer-assisted. The unrestricted classifications in the two conjectures still require control over more runs.

The independent exclusions needed for weight-14 trinomials are now complete computationally. A root with input weight at most 11 has at most 11 runs. For ten or eleven runs the command `python3 -B low_squares.py r 5 11` imposes the input-weight cap 11 symbolically. The two searches visit 2,323 and 619 nodes and have no solutions. In the unrestricted calculations for at most nine runs, all four-bit square roots have weight at most six, and five-bit square roots have weight at most nine. The variable families of three-bit inputs also satisfy the latter bound. Hence (input weight, square weight) cannot be (9,4), (10,4), (11,4), (10,5) or (11,5). The mathematical reduction from the three-term polynomial case with a dyadic endpoint to these five exclusions is verified in Lean. The finite searches for the roots are separate exact calculations.
