# Finite maxima in Koizumi's Euclidean lattice problem

For an integer N≥1, let f(N) be the greatest cardinality of a finite subset of the integer plane in which every triple, including repeated points, has |area−N| strictly greater than its diameter. Koizumi's discrete characterization uses this problem to study the measurable-set question. Numerical values at fixed N give finite cases only.

[Koizumi's original note](https://jkoizumi144.com/notes/erdos352.pdf) · [prior exact upper bounds through N=26](https://www.erdosproblemaday.com/report/352) · [prior witness lower bounds through N=40](https://github.com/KitaKen1/erdos352-koizumi-n-avoiding-witness-table).

Take two points of greatest distance. A repeated triple using them forces this distance to be strictly below N. Translate, permute coordinates and reflect to normalize the diameter pair to a=(0,0), b=(u,v), 1≤u<N and 0≤v≤u, with D=u²+v²<N². The singleton is handled separately. Every other point must lie in the intersection of the two closed disks of squared radius D and form an allowed triple with a,b. Test triples exactly by squaring the absolute difference of twice the unsigned area and 2N: this square must exceed four times the largest squared edge length.

At each node maintain a feasible chosen set F containing both endpoints and a list L of candidates such that adjoining any single candidate is feasible. Join p,q when they can be adjoined together, testing their mutual distance and every triple (p,q,r) with r in F. Greedily partition L into independent classes in this graph. A completion uses at most one vertex of each class. To test whether it exceeds a given bound K, branch on the highest occupied class and its unique point p. Use only earlier classes and retain points jointly feasible with p. Classes whose index plus |F| cannot exceed K require no branch. This exhausts every improving completion, and each recursive node has fewer candidates.

Each certificate lists the coordinates of a maximizing set in a single line. The four integers in a C++ verifier output row are N, the verified maximum, the number of normalized diameter vectors, and the number of visited nodes.

The separate C++ verifier verify.cpp rebuilds the signed-vector census, reverses the vertical candidate order, uses the shoelace determinant, and checks every witness triple with repetitions. It reproduced all of the following maxima with different coloring trees.

| N | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| f(N) | 54 | 56 | 60 | 61 | 63 | 65 | 69 | 69 | 72 | 74 | 76 | 78 | 80 | 82 | 86 | 88 | 89 | 93 |

The lower values through N=40 agree with the earlier published witness table. At N=41 the search found 86 admissible sites and excluded 87, so any globally valid bound f(N)≤BN must have B≥86/41.

## Reproduction

Run these commands from this directory, using Python 3 and a C++17 compiler named c++. The first command exhausts the search anew starting one below each claimed maximum. The second command independently checks all published coordinates and rules out a larger configuration. The third runs a slower pure-Python check for the indicated N.

```sh
python3 replay.py search
python3 replay.py verify
python3 replay.py python 27
```

Append a single N to either C++ command to restrict the replay. The runner exits nonzero on any disagreement. It builds in a temporary directory and requires no network, packages, or Lean installation.
