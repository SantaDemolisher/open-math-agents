# Six-mark prefixes with at most fourteen pair sums

For six increasing marks v₀ through v₅, subtract v₀ and regard the other five marks as variables. Each of the 21 unordered pair sums is then a linear form in five variables. Restrict these forms to the rational subspace given by the collision equations accumulated at a node.

When there are at most fourteen distinct restricted forms, the row space at a feasible terminal node has rank four. Reading the remaining line gives a primitive six-term integer ray r. Each of the 29 rays contains consecutive marks whose difference is one. Thus if the original marks are integers, the scaling factor is itself a positive integer.

Otherwise select fifteen representatives with different restricted forms. Any support satisfying the fourteen-sum bound must identify two representatives. For each of the 105 pairs, intersect the current subspace with the corresponding collision equation. Discard intersections incompatible with the strictly increasing marks. The remaining intersections have larger rank. The selection favors representatives with few feasible collisions. Its choice affects verification time only. No slope bound enters this construction.

The reduced directed acyclic graph has 1, 4, 14, 36, and 32 nodes at ranks zero through four. Among its 87 nodes, 29 are rays. Counting feasible pairs with multiplicities gives 268 edges. The standalone verifier checks all 105 pairs at each splitting node.

For a seventh mark y and a six-mark prefix S, suppose |2(S ∪ {y})| ≤ 16. The union of 2S and y+S cannot be disjoint, since |2S| ≥ 11 and |y+S| = 6. Thus y+sᵢ=sⱼ+sₖ for some three prefix marks. If sₘ=b+d rₘ, it follows that y=b+d(rⱼ+rₖ−rᵢ). The new coordinate therefore lies strictly above r₅ and at most 2r₅. Enumerating this integer interval for the 29 rays leaves 32 oriented seven-mark supports, or 17 up to reversal.

Run `python3 verify_prefix_dag.py` from this directory to replay. The verifier also compares the derived supports with direct enumeration of the normalized coordinate sets in [0,9]. The range [0,9] enters only in that final comparison.
