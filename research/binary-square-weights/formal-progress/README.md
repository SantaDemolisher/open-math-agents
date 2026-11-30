# Replaying the polynomial and run proofs

Use Lean 4.33.1 and the Mathlib version pinned by Left to Solve. From a configured Mathlib workspace, run `lake env python3 /path/to/formal-progress/check_sources.py`. The script compiles all sources in dependency order in a temporary directory. The local project statement dependency here defines only its binary digit-sum function.

[A261593FourteenComplete.lean](A261593FourteenComplete.lean) proves the full four-support exclusion. For any natural polynomial with odd constant term, exactly four occupied coefficients and coefficient weight 14, the coefficient weight of its square differs from 14. [TwoRunMaximum.lean](TwoRunMaximum.lean) classifies equal weights for exactly two positive runs and proves the largest member at each k≥5. [FourteenProductTwo.lean](FourteenProductTwo.lean) verifies the two-bit product exclusion under the input and square budgets. Other modules prove the three-run large-gap bound at weight 14, the 87-bit example, and seven-support shape exclusions. The original theorem files compiled in the pinned environment; a clean replay of the expanded portable set runs separately.

