# Minimum number of binary runs for infinitely many equal-weight squares

Let R(k) be the least r for which infinitely many odd positive n with exactly r maximal binary runs satisfy w(n)=w(n²)=k. When no such integers form an infinite family, leave R(k) undefined.

| k | R(k) |
| --- | --- |
| 1 through 11 | undefined |
| 12 | 4 |
| 13 | 5 |
| 14 | undefined, by the computer-assisted finiteness argument in this archive |
| 15 | 6 |
| 16 | 4 |
| 17 | 5 |
| every k≥18 | 4 |

The finiteness for k≤11 and infinitude for k=12,13 and k≥16 are prior results of Hare, Laishram and Stoll and of Aloui et al. The full weight-14 finiteness argument and explicit weight-15 family are in the main note. For k=15 alone, the minimum of six runs below does not rely on weight-14 finiteness.

The three-run and four-run classifications in the neighboring sections give every entry except the distinction between five and six at k=15. The two-block witness at weight 15 uses X=524289 with two binary runs and Y=275414254593 with four. Their respective weights are 2 and 13. The weights of X², XY and Y² are 3, 5 and 7. For every h≥59, X+2^hY has six runs and equal weight 15 before and after squaring.

To exclude an infinite family with exactly five runs, exhaust the high window separately for each of the 1,001 positive five-tuples of widths summing to 15. With the notation of RunCountBound.md the test interval for the final start is 32H<h≤32H+32. Use the lower-bit and upper-run pruning inequalities in FiveRuns.md at all prefixes. At the last level, intersect the candidate range with the high window. When shifts beyond a separation threshold have identical weight, test the first representative in the high window if that threshold or any larger shift is admissible. This change preserves at least one representative for every stable tail intersecting the window. The exact search visited 6,155,520,228 prefixes and checked 27,258,143,807 final candidates. There were no witnesses. The finite-window equivalence gives finiteness with five runs at this weight.

Compile run_window.cpp with an optimizing C++17 compiler and run it with arguments 5 15. A found witness would print its run widths, noninitial starts, and H. The observed empty result and counters are recorded in five-15-window.log. Four runs gave independent agreement with the direct positive-term enumeration. This is an exhaustive computer-assisted lower bound on the number of runs; the explicit upper-bound family is also verified in Lean.
