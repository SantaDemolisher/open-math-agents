# Exact finite rook searches

Both searches place one rook in each selected column with pairwise distinct rows. A partial placement has a set of squared Euclidean distances. Adding a rook can only enlarge this set. The search discards a partial placement immediately when its distinct-distance count exceeds the stated cap. If no assignment survives on some subset of columns, no full permutation can satisfy the cap. Rows and columns are numbered from zero.

## Sixteen rooks

The cap is eight. The standalone verifier `verify_rook16.py` uses the seven columns **0, 1, 4, 9, 15, 7, 13**, in that order. Every possible distinct assignment of rows from 0 through 15 is represented. The verifier uses **no symmetry reduction**. Each distance is represented by its bit number in an exact integer bit set. The counts below include the empty assignment.

| Depth | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Surviving assignments | 1 | 16 | 240 | 3,360 | 43,680 | 13,468 | 176 | 0 |

The seven columns are selected positions, and their order is only used to make pruning efficient. A diagonal placement on seven consecutive columns has six distinct distances. The matching construction on the whole board, given by column 4i+j and row 4j+3−i for 0≤i,j<4, has nine squared distances: 17, 34, 68, 85, 136, 153, 170, 221 and 306. Thus the finite minimum is nine.

The auxiliary C++ check uses the same first seven columns and reflects the first assigned row into 0 through 7. The bijection y↦15−y preserves all squared distances and all row inequalities. Its nonempty-depth counts are exactly half the full Python counts. The standalone Python verifier suffices to reproduce this result.

## Twenty-five rooks

The cap is thirteen. The C++ verifier `check_rook25.cpp` uses columns in the following order.

`0, 1, 4, 10, 12, 17, 24, 20, 6, 14, 22, 3, 9, 19, 5, 2, 7, 8, 11, 13, 15, 16, 18, 21, 23`

All row choices 0 through 24 are considered, with one symmetry reduction. At the first column, only rows 0 through 12 are needed. The map (x,y)↦(x,24−y) takes every placement whose first row is 13 through 24 to an included placement and preserves each squared distance. The central first row 12 is included, so the counts should not be doubled indiscriminately. There are no other symmetry reductions. The verifier tracks multiplicities of each squared distance. When it abandons a child early, it rolls back exactly the increments made by that child before moving to the next row.

| Depth | Surviving assignments |
|---:|---:|
| 0 | 1 |
| 1 | 13 |
| 2 | 312 |
| 3 | 7,176 |
| 4 | 157,872 |
| 5 | 3,315,312 |
| 6 | 5,613,363 |
| 7 | 1,954 |
| 8 | 61 |
| 9 | 26 |
| 10 | 13 |
| 11 | 1 |
| 12 | 1 |
| 13 | 1 |
| 14 | 1 |
| 15 | 1 |
| 16 | 1 |
| 17 | 1 |
| 18 | 1 |
| 19 through 25 | 0 |

On the whole board the construction places column 5i+j in row 5j+4−i for 0≤i,j<5. The fourteen squared distances are 26 times 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25 and 32. Thus the finite minimum is fourteen. A standard C++17 compiler is sufficient. The saved text output reproduces the row counts above.

These lower bounds come from finite integer searches. The Lean file for the universal upper bound is checked separately.


## Thirty-six rooks

The exhaustive search excludes eighteen distances. Its column order is

`0, 1, 4, 9, 15, 22, 32, 34, 25, 12, 28, 18, 7, 30, 3, 20, 35, 5, 10, 14, 16, 19, 31, 23, 26, 11, 13, 17, 21, 24, 27, 29, 33, 2, 6, 8`.

The sole symmetry reduction reflects (x,y) to (x,35−y), which leaves every squared distance the same. It suffices to traverse the 18 first rows from 0 through 17. Every one of the 35 distinct second rows is tested for every first row, for 630 disjoint nonempty two-row branches. All later rows are considered. Each step keeps distinct rows and discards a new assignment precisely when the number of distinct squared distances first exceeds eighteen. The rolled-back distance counters maintain the exact palette on each branch.

| Depth | Surviving assignments |
|---:|---:|
| 0 | 1 |
| 1 | 18 |
| 2 | 630 |
| 3 | 21,420 |
| 4 | 706,860 |
| 5 | 22,619,520 |
| 6 | 701,205,120 |
| 7 | 194,616,851 |
| 8 | 17,139 |
| 9 | 273 |
| 10 | 73 |
| 11 | 16 |
| 12 | 12 |
| 13 | 12 |
| 14 | 10 |
| 15 | 9 |
| 16 | 9 |
| 17 through 36 | 0 |


The rotation of the 6×6 grid gives nineteen distances. **The computational minimum for 36 rooks is nineteen.** The source is `check_rook36.cpp`, and the combined counts and nineteen squared distances are in `check_rook36.json`. Compiling with C++17 and running without arguments traverses all first and second rows allowed by the symmetry. The local run used both arguments to partition that same traversal by first and second row for checkpointing. The reported counts include a single empty root and one copy of each first-row prefix.
