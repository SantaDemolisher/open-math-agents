# Koizumi's lattice maximum and Erdős's planar measure threshold

For each positive integer N, f(N) is the largest size of an integer lattice set such that the distance between each triangle's unsigned area and N strictly exceeds the triangle diameter. Repeated vertices are included. Let C be the supremal area of a measurable planar set avoiding a unit-area triangle. The ratio f(N)/N is bounded by C for every N and converges to C, allowing infinity.

**KoizumiSharpLimit.lean** is one self-contained Lean file importing Mathlib. The declarations `KoizumiEuclideanTransfer.koizumi_transfer`, `KoizumiLimit.finite_le_continuum`, `KoizumiLimit.tendsto_ratio`, and `KoizumiMaximum.attained` give the exact open-unit-square witness, the individual upper bound, the extended-real limit, and attainment of each finite maximum. The limit proof uses a deterministic covering of each compact avoider by occupied lattice cells.

**Proof.md** gives the geometric proof, the finite-component refinement, and the attribution to Koizumi's earlier qualitative equivalence. **ScaleComparison.md** gives a separate discrete scale-comparison bound with an explicit integer block construction. **FiniteDeficit.md** proves a square-root deficit for at most three components. The finite-component refinements and block-construction bounds in the notes are written proofs; the Lean file covers the unrestricted constant transfer and limit.

The source was tested with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Mathlib project at that revision, run

```sh
lake env lean /absolute/path/to/KoizumiSharpLimit.lean
```

The final three commands in the source print the axioms used. The argument leaves the finiteness of C open. [J. Koizumi, *Triangles in a Planar Measurable Set*](https://jkoizumi144.com/notes/erdos352.pdf)
