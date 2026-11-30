# Structure of Koizumi's lattice problem and the three-body continuum case

- **KoizumiSecondOrder.md** gives the exact square-root correction to the low-triangle maximum and proves the disk limit shape.
- **ThreePieceGap.md** proves a strict uniform gap for Mauldin's three-body large-rainbow case and deduces eventual equality of the one-, two- and three-component lattice maxima.
- **CommonConvexBody.md** proves the four-translate common-core continuum estimate. **CommonPolytopes.md** extends the threshold to seven parallelogram translates and eight triangle translates.
- **FourTranslateLattice.md** applies the four-translate common-core result to eventual lattice maximizers.
- **KoizumiFiniteDeficit.md** gives explicit finite upper estimates for the deficit before the asymptotic rigidity argument.
- **KoizumiScaleComparison.md** compares two arbitrary scales, and **KoizumiIntegerBlocks.lean** formally verifies the exact integer block construction with (k−1)² sites per input site at scale k²M.
- **KoizumiProjectionRuns.md** gives uniform bounds if the integer projection in one rational direction has a bounded number of long gaps.
- **TriangleHypergraph.md** and **FourPiecePatterns.md** describe realizability constraints and a sufficient condition for four arbitrary connected pieces.

The geometric proofs use the equality case of Sas's inscribed-triangle inequality and Mauldin's redistribution lemma where cited. The unrestricted measurable-set problem remains open. The block theorem is covered by KoizumiIntegerBlocks.lean. TriangleHypergraph.lean formalizes signed/unsigned column equivalence and the link-order transitivity identity. The asymptotic and continuum results in this bundle are written proofs.

With Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake env lean /absolute/path/to/KoizumiIntegerBlocks.lean` from the Mathlib project.

`KoizumiRowCertificate.lean` formalizes the integer rectangle bound for a chain of rows. `KoizumiCorollaries.lean` derives the cofinal threshold and supremum statements from its imported Koizumi limit modules.
