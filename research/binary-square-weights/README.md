# Odd integers with equal binary weights at 14 and 15

This research note addresses Conjecture 1 of Aloui, Jamet, Kaneko, Kopecki, Popoli and Stoll. Write w(n) for the number of ones in the binary expansion of n, and let S(k) consist of the odd positive integers n for which w(n)=w(n²)=k. The authors proved finiteness for k=9,10,11 and conjectured finiteness for k=14,15. [Research article](https://arxiv.org/abs/2203.05451) · [Published version](https://doi.org/10.1016/j.tcs.2022.10.018)

**At weight 15, S(15) is infinite.** An explicit one-parameter family works for every h≥59. Lean checks this assertion, including infinitude.

**At weight 14, our computer-assisted argument gives finiteness of S(14).** Lean checks the equivalence between infinitude and the existence of a polynomial with one of six possible support sizes. The accompanying arguments and integer computations exclude each size. The exclusions use published sparse-square and sparse-product theorems. Their full deduction is available here for independent review. The archive does not yet contain an end-to-end Lean proof of finiteness.

## An explicit infinite family for 15

Set A=524289 and B=275414254593. For every h≥59 let n=A+2ʰB. The binary expansions of A and B contain two and thirteen ones, respectively. The occupied positions of the three square blocks, indexed from zero before shifting, are

| Block | Positions |
| --- | --- |
| A² | 0, 20, 38 |
| 2AB | 1, 11, 31, 49, 58 |
| B² | 0, 11, 38, 39, 40, 68, 76 |

In n² these blocks start at positions 0, h and 2h. Their positions are disjoint, so the square has 3+5+7=15 ones. Every n is odd and the family grows strictly with h.

There is a two-parameter extension. For any t≥3 put U=2ᵗ, V=2^(2t−1), a=1+V and b=1+U+(U−1)V+V². As h varies over all sufficiently large integers, a+2ʰb runs through infinitely many odd integers of weight t+5 with square of weight 15. Indeed U²=2V gives ab=V³+1+U(V+1)² and b²=V⁴+7V²+1+2U(V³+1). The weights of a², ab and b² are always 3, 5 and 7. The equal-weight example uses t=10. Both results are in [the Lean source](BinarySquareWeights.lean).

## Why six exclusions suffice for 14

For a polynomial P with nonnegative integer coefficients set W(P)=Σᵢ w([Xⁱ]P). The following criterion holds for every positive k. The set S(k) is infinite precisely when there exists a nonconstant P with odd constant term such that W(P)=W(P²)=k.

For the backward implication, evaluate P at 2ʰ. Once h exceeds the bit lengths of every coefficient of P and P², each coefficient occupies its own interval. This gives the desired weights for infinitely many different values.

For the forward implication, write each n in an infinite set of solutions as a sum of k powers of two, with strictly increasing exponents e₀=0<⋯<eₖ₋₁. Its square starts with k(k+1)/2 labeled powers. A diagonal pair has exponent 2eᵢ and an off-diagonal pair has exponent eᵢ+eⱼ+1. Each carry merges two equal exponents and increases that exponent by one. There are finitely many possible forests of labeled merges and finitely many orders of the final k roots. Infinitely many solutions have the same forest and the same final ordering.

Record all consecutive input exponent gaps, and the gaps between successive final root exponents. Dickson's lemma gives two different solutions for which the second vector is at least the first in every coordinate. Let xᵢ be the first input exponents and vᵢ their respective increases. Then v₀=0 and the vᵢ are nonnegative, nondecreasing and not all zero. At every merge, the two affine exponent expressions are equal in both solutions. Their increases agree. For P(X)=Σᵢ2^(xᵢ)X^(vᵢ), the same merge therefore combines terms of the same degree in P², with their scalar powers of two equal. The input terms grouped at one degree have distinct xᵢ. The output terms grouped at one degree have distinct initial root exponents. Thus W(P)=W(P²)=k. The Lean source includes the full proof of the criterion.

If S is the support of P and m=|S|, every element of S+S occurs in P². There are at least 2m−1 such sums, obtained from S+min S and max S+S, which meet at one point. Each nonzero coefficient contributes at least one bit. For k=14 this gives m≤7. An odd constant term and positive degree give m≥2. These are the six cases in the table.

| m | Exclusion and computation |
| --- | --- |
| 2 | A normalized binomial gives two odd factors. Sparse-product bounds, sparse-square classifications and exact division exhaust them. [Two factors](two/TwoBlocks.txt) · [Binomial factor](two/BinomialExclusion.txt) |
| 3 | The outer products occur separately. A middle square can meet one outer-pair product at an arbitrary binary displacement. Finite generation and stability for large displacement handle the cases. [Heavy endpoints](three/ThreeHeavy.txt) · [A power-of-two endpoint](three-four/ThreePureEndpoint.md) |
| 4 | The sumset and the budget restrict collisions. The eight-position shape and the four-term arithmetic progression are excluded by the isolated coefficient weights and compatible shifts in the mixed slots. [Four coefficients](three-four/FourSupport.md) |
| 5 | Counting and Freiman’s integer 3k−4 theorem restrict the shapes. Odd parts and powers of two are dealt with separately, including unbounded families. [Five coefficients](five-seven/FiveSupport14.txt) |
| 6 | The remaining shapes have few excess bits in the square. Single-bit slots give effective bounds on odd parts, and the valuation constraints close the finite cases. [Six coefficients](five-seven/SixSupport14.txt) |
| 7 | The support is a progression or a progression with one hole. The square has at most one bit beyond one per occupied position. [Seven coefficients](five-seven/SevenSupport14.txt) · [Short direct proof for arbitrary positive coefficients](five-seven/SevenUniversal14.txt) |

This proves finiteness without enumerating the elements of S(14). Each numerical bound in the enumerations applies to a normalized case proved exhaustive in the corresponding text. The computations use no sampling.

## Effective bounds and exact small families

A carry forest also gives an explicit upper bound whenever a fixed pair of input and output weights has finitely many odd solutions. Put d=k−1 and R=k(k+1)/2−l for input weight k≥2 and square weight l. Every finite family has largest binary exponent at most d(R+2)·2^(d−1). For k=l=14 this gives 4,952,064. The same argument supplies a finite, generally impractical window for deciding infinitude at any fixed admissible pair. [Determinant bound and decision window](bounds/FiniteBitBound.txt)

Exactly 205 odd equal-weight-14 solutions have at most three maximal runs of ones in their binary expansion. The counts for one, two and three runs are 1, 23 and 181. The largest three-run solution has binary length 35. An example with more runs, 77,672,895,924,776,174,610,415,617, has binary length 87. Section 7 of Aloui et al. reports a search below 2⁸⁰ and discusses the related twisted weights (14,15). [Proof and example](bounds/ThreeRuns.txt) · [All 205 integers](bounds/three-runs.json) · [Exact enumeration](bounds/three_runs.py)

For an odd integer whose binary expansion is b ones, g zeros and a ones, equality of its digit weight and square weight has a complete classification for every positive a,b,g. Three disjoint systems of linear inequalities describe all solutions, with an exact count and largest member at each weight. With four runs of total weight 14 there are 573 solutions. The greatest has 38 bits. Two separate C++ implementations agree on the full list. [Two runs at every weight](bounds/TwoRuns.md) · [Four runs, finite search and counts](bounds/four-runs/RunCountBound.md)

The minimum of W(P²) over polynomials with exactly seven positive integer coefficients is 17. The consecutive coefficient list (1,1,2,2,4,2,4) attains it. The lower bound is an exact computation using the integer 3k−4 theorem, valuation constraints and odd residues modulo eight. Two implementations replay the 574 cases independently. [Sharp bound proof](five-seven/SevenSharp17.txt) · [Standard-library replay](five-seven/seven_standard.py)

The exact minima of W(P²) for support sizes one through nine are 1, 3, 5, 8, 11, 14, 17, 20 and 23. The eight-term minimum is attained at exponents 0,1,2,3,4,5,8,9 with coefficients 1,1,2,2,2,2,2,2. [Minimizers, lower bounds and executable verifier](minima/README.md)

The seven-support exclusion for the weight-14 conjecture is now fully formal: for every polynomial P over the natural numbers with exactly seven occupied coefficients, Lean proves W(P²)≥15. [Lean source](SevenSupportTheorem.lean) · [Axiom report](seven-lean-axioms.txt)

For every weight k, the odd equal-weight squares with exactly three runs of binary ones have binary length below 6k. At k=15 there are exactly 235, despite the infinite unrestricted family. [Proof over all weights and enumeration through k=45](bounds/three-general/README.md)

Lean now proves the four-coefficient exclusion end to end, including the mixed endpoint cases. The two-run classification and largest member are also formalized. [Formal proofs and replay instructions](formal-progress/README.md)

For exactly three runs and every k≥6, the greatest solution has 3k−7 binary digits and an explicit formula. For exactly four runs, infinitely many solutions exist precisely at k=12, k=16 and k≥18. Five runs are necessary and sufficient for infinitude at weights 13 and 17. [Three-run maximum and full classification](bounds/three-general/README.md) · [Four-run infinitude spectrum](bounds/four-spectrum/README.md)

At weight 14 there are exactly 1,174 solutions with five binary runs. The largest has 65 digits. Including the smaller run counts gives 1,952 solutions with at most five runs. [Proof, replay and exact list](bounds/four-runs/FiveRuns.md)

For roots with a bounded number of binary runs, an exact classification verifies the four- and five-bit square conjectures without any bound on the lengths of the runs or the input weight. The same signed-carry argument gives effective eventual periodicity of the infinite-weight spectrum for each fixed polynomial and run count. [Sparse-square classifications](sparse-squares/README.md) · [General theorem](bounds/RunPresburger.md)

At weight 15 the minimum number of binary runs permitting an infinite family is exactly six. The corresponding minimum is five at 13 and 17, and four at 12, 16 and every weight at least 18. [Complete minimum-run table and exact exclusion](bounds/four-runs/MinimumRuns.md)

The seven-coefficient minimum 17 occurs on exactly four supports up to reflection, translation and dilation. On the three non-arithmetic-progression supports the coefficient patterns are rigid up to the stated dyadic rescalings. The four patterns also classify every minimizer having only powers of two as coefficients. [Equality cases and exact replay](five-seven/SevenEquality17.md)

Lean verifies explicit four-run families at every indicated infinite weight and forces arithmetic-progression support in the weight-14 three-term case. With a dyadic endpoint the five remaining root profiles are independently excluded by the sparse-square computation. [Formal sources](formal-progress) · [Root exclusions](sparse-squares/README.md)

## Reproduction

Run `python3 verify.py` with assertions enabled, Python 3.10 or newer, SymPy, and clang++ with C++17 and 128-bit integers. The script regenerates the finite cases, compiles the search programs in temporary storage, and checks the results. No network connection is needed once the dependencies are installed. The [replay transcript](replay.txt) records the result of the local run.

[BinarySquareWeights.lean](BinarySquareWeights.lean) imports Mathlib. It was checked with Lean 4.33.1 and the Mathlib revision pinned by the Left to Solve project. Use `lake env lean BinarySquareWeights.lean` in an environment with that Mathlib version. The axiom reports cover the support-size reduction, conditional assembly of the six exclusions, the explicit weight-15 family and the general construction.

The sparse-product bounds used for two- and three-bit products are Theorems 2.1 and 2.2 of Kaneko and Stoll. The low-weight square classifications are used only within the input-weight ranges established by Aloui and coauthors. [Products of integers with few nonzero digits](https://arxiv.org/abs/2112.03077) · [On the binary digits of n and n²](https://arxiv.org/abs/2203.05451)

Prepared with Codex for review through Left to Solve. Project review and independent mathematical priority remain open.

[Exact input-weight bounds for sparse squares](sparse-squares/InputWeight.md) · [Compact three-term heavy-endpoint calculation](three/TriHeavyCompact.md) · [Polynomial minima and the ten-term interval](minima/README.md)

For arbitrary run count r and weight k≥3r−2, the least admissible odd word has square weight k exactly when r is zero or one modulo three. The exact three-run minimum follows alongside the previously determined maximum. [Elementary proof using binary long division](three-four/LeastRunWord.md)

Up to translation, dilation and reflection of the support and multiplication of the coefficients by an affine power of two, precisely four seven-term polynomials attain the sharp minimum of 17. The complete equality proof includes arbitrary positive integer coefficients. [Four templates and clean standalone replay](seven-equality/SevenEquality17.md)
