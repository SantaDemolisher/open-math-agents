# Minimum square weight for a polynomial with a prescribed support size

For a polynomial over the nonnegative integers, let W be the sum of the numbers of binary ones in its coefficients. The minimum of W(P²) for exactly m occupied positions is as follows.

| m | Minimum | Exponents of a minimizer | Its coefficients |
| ---: | ---: | --- | --- |
| 1 | 1 | 0 | 1 |
| 2 | 3 | 0,1 | 1,1 |
| 3 | 5 | 0,1,2 | 1,2,2 |
| 4 | 8 | 0,1,2,3 | 1,1,2,2 |
| 5 | 11 | 0,1,2,3,4 | 1,1,2,2,4 |
| 6 | 14 | 0,1,2,3,4,5 | 1,1,2,2,2,2 |
| 7 | 17 | 0,1,2,3,4,5,6 | 1,1,2,2,4,2,4 |
| 8 | 20 | 0,1,2,3,4,5,8,9 | 1,1,2,2,2,2,2,2 |
| 9 | 23 | 0,1,2,3,4,5,6,7,8 | 16,16,8,8,8,4,2,2,1 |

For m≤3 the lower bound is 2m−1 by counting occupied square coefficients, and the displayed lists attain it. The minimum at m=7 has two independent certificates in the [seven-position proof](../five-seven/SevenSharp17.txt). The verifier here handles m=4,5,6,8.

Let M be one less than the proposed minimum and write S for the exponent support. If W(P²)≤M then |S+S|≤M≤3m−4. By Freiman's integer 3k−4 theorem, S lies in an arithmetic progression of at most |S+S|−m+1 terms. After translation and dilation enumerate all m-element subsets of [0,M−m] that start at zero. Reflection preserves square weight. In each such shape choose a set E of at most M−|S+S| exceptional square positions. At the other positions a square coefficient must be a power of two.

For input odd parts oᵢ and valuations tᵢ, the raw term indexed by i≤j has valuation tᵢ+tⱼ+[i≠j]. Subtract an integer affine function of the physical exponents from t to normalize two adjacent valuations to zero; such neighbors exist in every shape here. Every relative valuation in a fixed slot is preserved. At any pure slot with at least two terms, an even number must attain the minimum valuation. After dividing out its minimal power of two, the slot sum is greater than one and a power of two, hence even. The verifier explicitly enumerates the even sets of minima, imposes integer linear equality and strict inequality, and intersects the constraints across all pure slots. It uses libisl's exact integer set operations.

On each surviving valuation region the verifier partitions further by the differences from a minimal term in each slot, truncating these differences at three. Sampling one integer point identifies a profile; removing the entire set defined by its equalities and lower bounds leaves precisely the uncovered region. There are finitely many truncated profiles, and the iteration terminates only when the region is empty. In a pure slot with a single term, both participating odd parts equal one. All remaining odd parts have four possible odd residues modulo eight. For a fixed choice, form L from the least positive odd representatives and the truncated shifts. The actual normalized sum is congruent to L modulo eight and at least L. Its weight is at least w(L mod 8)+[L≥8]. All residue choices either violate purity or exceed the total budget, counting each exceptional slot as having at least two bits.

Run `python3 -B verify_minima.py` with Python 3.10+ and libisl. If necessary set ISL_LIBRARY to the path of the local shared library. It regenerates the regions and checks the lower bounds; it verifies each indicated upper bound by exact multiplication as well. At m=8 it checks 52 shapes, 3,804 exception patterns and 209 surviving valuation profiles. The code contains no input height bound and the result is a computer-assisted proof.


For nine occupied coefficients the target to exclude is 22. The same proof uses modulus 16 and one refinement. If a unique term of lowest valuation has both odd parts forced to one, it contributes a single isolated low bit. Remove that term, credit its bit, and renormalize the remaining terms by their new minimum valuation. Repeating this rule cannot change the coefficient weight. For each such removal the program records inequalities requiring all other valuations to be strictly greater. These inequalities and the truncated differences on the remaining terms describe a region on which the same certificate applies. A designated exceptional slot still costs at least two in total. Run `python3 -B verify_nine.py` with libisl and a C++17 compiler. It regenerates 135 shapes, 23,855 exception sets and 2,341 valuation profiles. Every profile fails, and the displayed example has square weight 23 by direct multiplication.

For ten occupied coefficients the minimum is either 26 or 27. The same modulus-16 verification eliminates every square weight of 25 or less. The witness with coefficients (32,16,16,8,8,8,4,2,2,1) at consecutive degrees attains 27. Run `python3 -B verify_ten.py` for the full proof, which checks 384 support shapes, 156,589 exceptional subsets and 33,726 valuation profiles. Determining which endpoint is sharp remains open here.
