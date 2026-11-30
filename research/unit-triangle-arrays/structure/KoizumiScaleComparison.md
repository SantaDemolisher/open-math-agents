# Comparing Koizumi's lattice maximum across scales

For positive integers M,N with N≥4M, Koizumi's Euclidean N-avoiding maximum satisfies
```
f(N) ≥ (√(N/M)−2)² f(M).
```
For any integer k≥2 one has the stronger completely explicit block construction
```
f(k²M) ≥ (k−1)² f(M).
```
In particular f(N)/N converges in the extended reals to sup_M f(M)/M. This argument is entirely discrete apart from an optional random shift used to obtain the first displayed factor without a floor. [Koizumi's definition](https://jkoizumi144.com/notes/erdos352.pdf)

Fix an M-avoiding set F. For an ordered possibly repeated lattice triple a,b,c let A₂ be its signed doubled area, d its Euclidean diameter, and W the sum of its x and y spans. The gap to +2M is greater than 2d for a triple with positive orientation. For a negative orientation, the gap to +2M is also greater than 2d by absolute-area avoidance, or by d<M from repeated triples. Consequently |A₂−2M|>2d≥W, and since W and A₂−2M are integers, |A₂−2M|≥W+1.

Put λ=√(N/M). Replace each λa by its closed axis-parallel square of side L=λ−2. For a triple from these squares, write A′₂ for its signed doubled area. The first-order change from λ²A₂ is at most λLW. Indeed the linear terms pair the three displacements with opposite sides; their absolute sum is bounded by (L/2) times the sum of the scaled Manhattan side lengths, which is 2λW. The quadratic part is the doubled area of a triangle of three offsets in a square of side L and is at most L² in absolute value. It follows that
```
|A′₂−2N| ≥ λ²(W+1)−λLW−L² = 2λW+4λ−4.
```
The new Euclidean diameter is at most λd+√2 L≤λW+√2 L. Since 4λ−4>2√2(λ−2) for every λ≥2, every new triangle has signed doubled area separated from +2N by more than twice its diameter. Reversing orientation gives the unsigned N-avoidance inequality. The argument permits coinciding centers and all choices of offsets.

The squares of positive side L are disjoint for distinct sites. Average their number of lattice points over a common translation modulo the integer lattice: the mean is their total area L²|F|, so at least that number occurs for some translate. When L=0 the claimed bound is zero. For integral λ=k, take the explicit set of integer points kF+{0,…,k−2}². After common translation each block belongs to the required closed square and the blocks are disjoint, giving (k−1)²|F|.

For an alternative entirely deterministic all-N bound, every closed square of side L contains at least ⌊L⌋² integer sites; hence f(N)≥⌊√(N/M)−2⌋²f(M), sufficient for the same limit. In fact fixing M and taking the lower limit gives liminf_N f(N)/N≥f(M)/M for every M. The upper limit is at most the supremum by definition.
