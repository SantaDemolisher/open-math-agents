# Input-weight bounds for sparse odd squares

For odd positive n, let w(n) be its number of binary ones.

- If w(n²)=4, the list in README.md is complete whenever w(n)≤20.
- If w(n²)=5, the list in README.md is complete whenever w(n)≤11.

We use two exact finite coverings. At most nine runs of ones are covered with arbitrary run lengths and gaps by the unrestricted calculation in [the main note](README.md). For more runs, an input weight bound k implies at most k runs. For each missing run count r from ten to k, intersect the original signed-carry search domain with the single inequality that the sum of run lengths is at most k (or a larger bound). The separating zero gaps remain unbounded. Each recorded equality set for that square weight is empty.

The lists and three parametric families are those of Aloui et al. Theorem 2 in their article proves the lists for input weights up to 17 (four ones in the square) and 15 (five ones). [Aloui et al.](https://arxiv.org/abs/2203.05451)

Run `python3 -B replay_bounded.py` with Python 3 and libisl to regenerate every restricted calculation and compare the resulting cells and node counts. The unrestricted tables for at most nine runs have their own regeneration and set-equality checks in the main note.

The unrestricted ten-run search also has no four-bit square, after 35,372 carry states. Thus a counterexample to the four-root list requires at least eleven runs, with unbounded lengths and gaps permitted. Regenerate with `python3 -B low_squares.py 10 4`.
