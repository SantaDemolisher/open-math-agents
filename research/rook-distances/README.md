# Finite rook-distance minima

The finite minima are 9, 14 and 19 distinct distances on boards with 16, 25 and 36 nonattacking rooks, respectively. Each verifier rules out the next smaller count and checks a matching placement. The complete column choices, symmetry reductions, pruning rules and survivor counts are in `RookFiniteChecks.md`.

## Reproduce

Use Python 3.10 or later and a C++17 compiler. Run these commands from this directory. The executables go into a temporary directory. The 36-rook run takes several minutes on the machine used for the saved results.

```sh
python3 verify_rook16.py
rook_build=$(mktemp -d)
c++ -O3 -std=c++17 check_rook25.cpp -o "$rook_build/rook25"
"$rook_build/rook25" > "$rook_build/rook25.txt"
diff check_rook25.txt "$rook_build/rook25.txt"
c++ -O3 -std=c++17 check_rook36.cpp -o "$rook_build/rook36"
"$rook_build/rook36" > "$rook_build/rook36.txt"
diff check_rook36.txt "$rook_build/rook36.txt"
shasum -a 256 -c SHA256SUMS
```

The saved 36-rook result was computed in 630 disjoint branches grouped by first row. `rook36-first-row-counts.json` records their 18 first-row subtotals. `check_rook36.txt` combines them in the same format produced by the unsliced verifier. The JSON summary also records the nineteen attained squared distances. The 16-rook output comes directly from its Python verifier and the 25-rook output comes directly from its C++ verifier.

The computational searches and the Lean proof of the general upper bound have distinct verification records.
