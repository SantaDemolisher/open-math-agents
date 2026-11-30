# Structure of Koizumi maximizers, N=27 through 44

For each integer N from 27 through 44, every maximum-cardinality N-avoiding lattice configuration has A+d<N for all its triples. Here A is unsigned area, d is Euclidean diameter, and repetitions are permitted. Therefore each maximizing set is the full lattice intersection of its convex hull. Indeed A+d is separately convex in the vertices; if every triple of the finite set is low, the same strict inequality holds on its convex hull. Any missing lattice site in that hull could be adjoined.

| N | Maximum size | Inequivalent maximizers |
|---:|---:|---:|
| 27 | 54 | 3 |
| 28 | 56 | 4 |
| 29 | 60 | 1 |
| 30 | 61 | 1 |
| 31 | 63 | 3 |
| 32 | 65 | 1 |
| 33 | 69 | 1 |
| 34 | 69 | 2 |
| 35 | 72 | 2 |
| 36 | 74 | 3 |
| 37 | 76 | 3 |
| 38 | 78 | 8 |
| 39 | 80 | 4 |
| 40 | 82 | 9 |
| 41 | 86 | 1 |
| 42 | 88 | 1 |
| 43 | 89 | 1 |
| 44 | 93 | 1 |

Every representative is connected by unit axis steps. The total number of inequivalent maximizing configurations across the 18 separately labeled scales is 49.

The files in forms/ give one coordinate list per equivalence class of maximizers under integer translations and the eight signed axis permutations. The program normalizes each image to coordinate minima zero, sorts its points, selects the lexicographically least image, and removes repeats.

The verifier first tests an explicit lower witness on every triple with replacement using exact integers. It then searches for every configuration reaching its witness size K. A repeated triple forces the diameter below N. Translation, reflections and axis swaps reduce every nontrivial diameter to endpoints (0,0),(u,v), 0≤v≤u and 0<u²+v²<N². The candidate sites lie in the intersection of the squared-radius u²+v² disks and must form an allowed triple with the endpoints.

At each node every remaining point is individually feasible with the chosen set. Two candidates are compatible when they are within the prescribed diameter and form allowed triples with every already chosen point. Properly color the compatibility graph greedily. A completion uses at most one site per color. Branch on the unique point in the highest occupied color, retaining only compatible candidates from earlier colors. Prune whenever the number of colors plus the chosen count cannot reach K. This covers all configurations of size at least K. At a node of size K, the verifier checks all triples for large area. If any candidate remains, its individual feasibility would give size K+1 and the verifier fails. The same run therefore certifies the upper bound and the assertion about every maximizer.

From this directory run `python3 replay.py` with Python 3 and a C++17 compiler named c++. Append one N to restrict to that scale. No network, dependencies, or Lean installation is required. Each output row reports N, its exact maximum, the count of normalized diameters, the number of visited nodes, the number of extremal leaves, the number of those leaves failing axis-step connectivity, and the number of inequivalent extremizers. The replay compares every recomputed coordinate representative byte-for-byte with the supplied canonical lists. Extremal leaves may represent a configuration more than once under different choices of diameter pair.

The previously published lower witnesses through N=40 were given by KitaKen1. The attached independent certificates are actual coordinate lists, and the structural claim concerns all optimizers. [Koizumi's model](https://jkoizumi144.com/notes/erdos352.pdf) · [Earlier N≤40 lower witnesses](https://github.com/KitaKen1/erdos352-koizumi-n-avoiding-witness-table) · [Earlier exact audits through N=26](https://www.erdosproblemaday.com/report/352)


For a second full enumeration run `python3 second_replay.py` (optionally followed by one N). It uses a separate C++ search, a different color-branch implementation and point order, and an independent Python canonicalization by successive quarter-turns and reflection. It compares the resulting orbit set against the published coordinate lists.
